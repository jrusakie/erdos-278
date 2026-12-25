import Frontier.Balance.Cost

/-! Cancel the private factors to recover both the original value
and the entire set of new rows landing in a given cell. -/
namespace Frontier.Balance
open Finset
open scoped Classical
noncomputable section
open Barrier Real
variable {s a b : Finset ℕ}

theorem scale_order {k B m n : ℕ} (h : Allowed k B s) (hm : m ∣ B) (ha : a ⊆ s) (hb : b ⊆ s)
    (he : m * part s a = n * part s b) : a ⊆ b := by
  have hi := h.indep
  let t := s \ ((a \ b) ∪ (b \ a))
  have ht : part t a = part t b := by
    refine prod_congr rfl fun p hp => ?_
    have h := (mem_sdiff.mp hp).2
    simp only [mem_union,mem_sdiff] at h
    apply if_congr _ rfl rfl
    tauto
  have hp : 0 < part t b := by
    apply prod_pos
    intro p hp
    have := hi.large p (mem_sdiff.mp hp).1
    split <;> omega
  rw [split_part ha hb,split_part hb ha,union_comm (b \ a) (a \ b),ht] at he
  rw [mul_left_comm m,mul_left_comm n] at he
  have hz := Nat.eq_of_mul_eq_mul_left hp he
  have hc : Nat.Coprime (∏ p ∈ a \ b, p) (∏ p ∈ b \ a, p) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    have hx := mem_sdiff.mp hp
    have hy := mem_sdiff.mp hq
    exact hi.sep p (ha hx.1) q (hb hy.1) (fun h => hx.2 (h.symm ▸ hy.1))
  have hj : Nat.Coprime (∏ p ∈ a \ b, p) m := Nat.coprime_prod_left_iff.mpr fun p hp =>
    (h.fresh p (ha (mem_sdiff.mp hp).1)).2.of_dvd_right hm
  have hd : (∏ p ∈ a \ b, p) ∣ ∏ p ∈ a \ b, (p-1) :=
    hc.dvd_of_dvd_mul_right (hj.dvd_of_dvd_mul_left
      (hz.symm ▸ dvd_mul_of_dvd_right (dvd_mul_left _ _) _))
  have hl (p : ℕ) (h : p ∈ a \ b) : 1 < p := hi.large p (ha (mem_sdiff.mp h).1)
  intro x hx
  by_contra h
  have hu : ∀ p ∈ a \ b, 0 < p-1 := fun p hp => Nat.sub_pos_of_lt (hl p hp)
  have hv : ∀ p ∈ a \ b, p-1 < p := fun p hp => by have := hl p hp; omega
  exact (prod_lt_prod_of_nonempty₀ hu hv ⟨x,mem_sdiff.mpr ⟨hx,h⟩⟩).not_ge
    (Nat.le_of_dvd (prod_pos hu) hd)

variable {k B : ℕ} {J : Type} {v u : J → ℕ} {x y : ℕ → J} {i j : J}

theorem scale (h : Allowed k B s) (hm : ∀ i, u i ∣ B) (hn : ∀ i, v i ∣ B)
    (he : entry s u x i = entry s v y j) :
    u i = v j ∧ bin s x i = bin s y j := by
  have hh : bin s x i = bin s y j := Subset.antisymm
    (scale_order h (hm i) (filter_subset _ _) (filter_subset _ _) he)
    (scale_order h (hn j) (filter_subset _ _) (filter_subset _ _) he.symm)
  rw [entry,entry,hh] at he
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.cast_pos.mp (part_pos h.indep _)) he,hh⟩

theorem raw_nonzero (h : Allowed k B s) (hb : 2 ∣ B) (hu : ∀ i, 0 < u i) (x : ℕ → J) (i : J) :
    raw s u x i ≠ 0 := by
  intro he
  have hh := raw_exp h.indep hu x i
  rw [he,exp_zero,one_mul] at hh
  have hl : part s ∅ = 2*entry s u x i := by exact_mod_cast hh
  have hx : Nat.Coprime (part s ∅) 2 := by
    simp only [part,notMem_empty,ite_false]
    exact Nat.coprime_prod_left_iff.mpr fun p hp => (h.fresh p hp).2.of_dvd_right hb
  rw [hl,Nat.Coprime,Nat.gcd_eq_right (dvd_mul_right _ _)] at hx
  omega

theorem recover (h : Allowed k B s) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hm : ∀ i, u i ∣ B) (hn : ∀ i, v i ∣ B)
    (he : raw s u x i = raw s v y j) :
    u i = v j ∧ bin s x i = bin s y j := by
  have hh := raw_exp h.indep hu x i
  rw [he,raw_exp h.indep hv y j] at hh
  apply scale h hm hn
  exact_mod_cast (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hh).symm

end
end Frontier.Balance
