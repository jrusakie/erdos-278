import Frontier.Distinct.Euler

namespace Frontier.Detection
open Finset Grid
open scoped Classical
noncomputable section

theorem colors (k B d : ℕ) :
    ∃ (s : Finset ℕ) (g : ℕ → ℕ), (∀ p ∈ s, p.Prime ∧ k < p ∧ g p < d) ∧
      ∀ y < d, B * ∏ p ∈ s, letter id g y p < ∏ p ∈ s, p := by
  induction d with
  | zero => exact ⟨∅,fun _ => 0,by simp,by simp⟩
  | succ d ih =>
    obtain ⟨s,g,hs,hg⟩ := ih
    obtain ⟨t,ht,hb⟩ := batch (k + s.sup id) B
    have hst : Disjoint s t := by
      apply disjoint_left.mpr
      intro i hi hj
      have hh := (ht i hj).2
      have hh' : i ≤ s.sup id := le_sup (f := id) hi
      omega
    let a (i : ℕ) := if i ∈ s then g i else d
    have hin (i : ℕ) (hi : i ∈ s) : a i = g i := ite_eq_left hi
    have hout (i : ℕ) (hi : i ∈ t) : a i = d :=
      ite_eq_right (fun hs' => disjoint_left.mp hst hs' hi)
    refine ⟨s ∪ t,a,?_,?_⟩
    · intro p hp
      rcases mem_union.mp hp with hi|hi
      · rw [hin p hi]
        exact ⟨(hs p hi).1,(hs p hi).2.1,(hs p hi).2.2.trans (Nat.lt_succ_self _)⟩
      · rw [hout p hi]
        exact ⟨(ht p hi).1, (Nat.le_add_right _ _).trans_lt (ht p hi).2,Nat.lt_succ_self _⟩
    intro y hy
    rw [prod_union hst,prod_union hst]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hy) with h|he
    · have h₁ : ∏ i ∈ s, letter id a y i = ∏ i ∈ s, letter id g y i :=
        prod_congr rfl fun i hi => by rw [letter,letter,hin i hi]
      have h₂ : ∏ i ∈ t, letter id a y i = ∏ i ∈ t, i :=
        prod_congr rfl fun i hi => by rw [letter,hout i hi,ite_eq_right h.ne']; rfl
      rw [h₁,h₂,← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (hg y h)
        (Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr (fun i hi => (ht i hi).1.ne_zero)))
    · subst y
      have h₁ : ∏ i ∈ s, letter id a d i = ∏ i ∈ s, i :=
        prod_congr rfl fun i hi => by rw [letter,hin i hi,ite_eq_right (hs i hi).2.2.ne]; rfl
      have h₂ : ∏ i ∈ t, letter id a d i = ∏ i ∈ t, (i-1) :=
        prod_congr rfl fun i hi => by rw [letter,hout i hi,ite_eq_left rfl]; rfl
      rw [h₁,h₂,mul_left_comm]
      exact Nat.mul_lt_mul_of_pos_left hb
        (Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr (fun i hi => (hs i hi).1.ne_zero)))

variable {C : Type} [Fintype C] {v : Vector} {p a : C → ℕ} {d P : ℕ}

theorem supply (hP : 0 < P) (k B d : ℕ) :
    ∃ (C : Type) (_ : Fintype C) (p a : C → ℕ),
      Fresh P p ∧ (∀ i, k < p i) ∧ Range d a ∧ ∀ y < d, B * weight p a y < size p := by
  obtain ⟨s,g,hs,hg⟩ := colors (k+P) B d
  let p := fun i : ↥s => i.val
  have hp (i : ↥s) : (p i).Prime := (hs _ i.property).1
  have hl (i : ↥s) : k+P < p i := (hs _ i.property).2.1
  refine ⟨↥s,inferInstance,p,fun i => g i.val,⟨fun i => (hp i).pos,?_,?_⟩,
    fun i => (Nat.le_add_right _ _).trans_lt (hl i),fun i => (hs _ i.property).2.2,?_⟩
  · intro i j hi
    exact (Nat.coprime_primes (hp i) (hp j)).mpr (fun he => hi (Subtype.ext he))
  · intro i
    exact ((hp i).coprime_iff_not_dvd.mpr (fun hi =>
      (not_le_of_gt ((Nat.le_add_left _ _).trans_lt (hl i))) (Nat.le_of_dvd hP hi))).symm
  · intro y hy
    have hh := hg _ hy
    rw [prod_subtype s (fun _ => Iff.rfl),prod_subtype s (fun _ => Iff.rfl)] at hh
    exact hh

theorem sufficient (hP : 0 < P) (hd : 0 < d) (k B : ℕ) (v : Vector) :
    ∃ (C : Type) (_ : Fintype C) (p a : C → ℕ),
      Fresh P p ∧ (∀ i, k < p i) ∧ Optimal d p a v ∧ B * total d p a v < size p := by
  obtain ⟨C,hC,p,b,hp,hl,hb,hw⟩ := supply hP k (B * mass d v) d
  let _ : Fintype C := hC
  obtain ⟨a,ha⟩ := optimum hd p v
  obtain ⟨y,hy,hh⟩ := exists_max_image (range d) (weight p b) ⟨0,mem_range.mpr hd⟩
  have he : total d p b v ≤ mass d v * weight p b y := by
    rw [mass,sum_mul]
    exact sum_le_sum fun z hz => Nat.mul_le_mul_left _ (hh z hz)
  refine ⟨C,hC,p,a,hp,hl,ha,?_⟩
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ ((ha.2 _ hb).trans he))
  rw [← mul_assoc]
  exact hw y (mem_range.mp hy)

end
end Frontier.Detection
