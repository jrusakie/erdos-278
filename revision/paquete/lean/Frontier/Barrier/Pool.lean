import Frontier.Barrier.Size
import Mathlib.Combinatorics.Pigeonhole

namespace Frontier.Barrier
open Finset

structure Cluster (m R : ℕ) (s : Finset ℕ) : Prop where
  size : s.card = m
  lower : 2 * width m ^ 2 ≤ R
  upper : R ≤ 2 * width m ^ 4
  short : ∀ p ∈ s, p.Prime ∧ R ≤ p ∧ p < R + width m
  spaced : Separated R (gap m) s

theorem cluster (m : ℕ) : ∃ R s, Cluster m R s := by
  let B := width m
  have hb : 0 < B := lt_of_lt_of_le (by decide : 0 < 10) (lower_width m)
  let t := primes (B^4) \ range (2*B^2)
  let u := range (2*B^3+1)
  have hc : u.card * demand m < t.card := by
    unfold u t
    rw [card_range]
    refine lt_of_lt_of_le ?_ (le_card_sdiff _ _)
    rw [card_range]
    exact Nat.lt_sub_of_add_lt (supply m)
  have ht (p : ℕ) (hp : p ∈ t) : p/B ∈ u := by
    have h := mem_range_succ_iff.mp (mem_filter.mp (mem_sdiff.mp hp).1).1
    have he : B * (p/B) ≤ B * (2 * B^3) :=
      (Nat.mul_div_le _ _).trans (h.trans_eq (by ring))
    exact mem_range_succ_iff.mpr (Nat.le_of_mul_le_mul_left he hb)
  obtain ⟨j,hj,hp⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to ht hc
  let R := max (B*j) (2*B^2)
  let pool := t.filter (fun p => p/B = j)
  have hl : 2*B^2 ≤ R := le_max_right _ _
  have hw : B ≤ R :=
    (Nat.pow_le_pow_right hb (show 1 ≤ 2 by decide) |>.trans' (le_of_eq (Nat.pow_one B).symm)).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans hl)
  have hr : R ≤ 2*B^4 := max_le
    ((Nat.mul_le_mul_left B (mem_range_succ_iff.mp hj)).trans_eq (by ring))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (by decide)))
  have hs (p : ℕ) (hp : p ∈ pool) : p.Prime ∧ R ≤ p ∧ p < R+B := by
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
    rw [mem_range] at h₂
    have hi := Nat.lt_mul_div_succ p hb
    rw [he,Nat.mul_add,Nat.mul_one] at hi
    exact ⟨(mem_filter.mp h₁).2, max_le (by rw [← he]; exact Nat.mul_div_le _ _) (le_of_not_gt h₂),
      hi.trans_le (Nat.add_le_add_right (le_max_left _ _) _)⟩
  have hh (p : ℕ) (hp : p ∈ pool) : p ≤ 2*R := by
    have := (hs p hp).2.2
    omega
  obtain ⟨s,hsub,he,hsep⟩ := choose_spaced hh m (K := gap m) hp
  exact ⟨R,s,he,hl,hr,(fun p h => hs p (hsub h)),hsep⟩

end Frontier.Barrier
