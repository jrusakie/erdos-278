import Frontier.Barrier.Rows
import Mathlib.Data.Nat.GCD.BigOperators

/-! Any pairwise-coprime private factors greater than one distinguish
all allocations to one parity, without primality or separation estimates. -/
namespace Frontier.Barrier
open Finset
variable {s a b : Finset ℕ}

theorem split_part (ha : a ⊆ s) (hb : b ⊆ s) :
    part s a = part (s \ ((a \ b) ∪ (b \ a))) a *
      ((∏ p ∈ a \ b, (p-1)) * (∏ p ∈ b \ a, p)) := by
  have ht : a \ b ∪ b \ a ⊆ s :=
    union_subset (sdiff_subset.trans ha) (sdiff_subset.trans hb)
  have hd : Disjoint (a \ b) (b \ a) := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  unfold part
  rw [← prod_sdiff (f := fun p => if p ∈ a then p-1 else p) ht, prod_union hd]
  congr 1
  exact congrArg₂ (· * ·)
    (prod_congr rfl fun p hp => ite_eq_left (mem_sdiff.mp hp).1)
    (prod_congr rfl fun p hp => ite_eq_right (mem_sdiff.mp hp).2)

theorem part_order (hi : Independent s) (ha : a ⊆ s) (hb : b ⊆ s)
    (he : part s a = part s b) : a ⊆ b := by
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
  have hz := Nat.eq_of_mul_eq_mul_left hp he
  have hc : Nat.Coprime (∏ p ∈ a \ b, p) (∏ p ∈ b \ a, p) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    have hx := mem_sdiff.mp hp
    have hy := mem_sdiff.mp hq
    exact hi.sep p (ha hx.1) q (hb hy.1) (fun h => hx.2 (h.symm ▸ hy.1))
  have hd : (∏ p ∈ a \ b, p) ∣ ∏ p ∈ a \ b, (p-1) :=
    hc.dvd_of_dvd_mul_right (hz.symm ▸ dvd_mul_left _ _)
  have hl (p : ℕ) (h : p ∈ a \ b) : 1 < p := hi.large p (ha (mem_sdiff.mp h).1)
  intro x hx
  by_contra h
  have hu : ∀ p ∈ a \ b, 0 < p-1 := fun p hp => Nat.sub_pos_of_lt (hl p hp)
  have hv : ∀ p ∈ a \ b, p-1 < p := fun p hp => by have := hl p hp; omega
  exact (prod_lt_prod_of_nonempty₀ hu hv ⟨x,mem_sdiff.mpr ⟨hx,h⟩⟩).not_ge
    (Nat.le_of_dvd (prod_pos hu) hd)

theorem identify (hi : Independent s) (ha : a ⊆ s) (hb : b ⊆ s)
    (he : part s a = part s b) : a = b :=
  Subset.antisymm (part_order hi ha hb he) (part_order hi hb ha he.symm)

end Frontier.Barrier
