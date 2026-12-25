import Frontier.Hybrid.Growth
import Frontier.Hybrid.Frontier

/-! The search count for one layer is summed over all static anchor
tuples. Neither the anchor count nor the layer count is a hidden maximum. -/
namespace Frontier.Hybrid
open Finset
variable {I : Type*} [LinearOrder I]
variable {n b c : I → ℕ} {d : ℕ} {t : Finset I} {x y : Fin d} {e : I × I}

theorem aggregate (S U : Finset I) {q k : ℕ} (hp : 0 < q) (hq : q ≤ 2^k) :
    ((limited S q).map fun a => (limited U (2^k / weight S a)).length).sum ≤
      2^k * (k+1)^(S.card+U.card) := by
  calc
    _ ≤ ((limited S q).map fun a => (2^k / weight S a) * (k+1)^U.card).sum := by
      apply list_compare
      intro a ha
      have hh := (limited_upper hp ha).trans hq
      exact length_limited U (Nat.div_pos hh (weight_pos _ _)) (Nat.div_le_self _ _)
    _ = ((limited S q).map fun a => 2^k / weight S a).sum * (k+1)^U.card :=
      list_mul _ (fun a => 2^k / weight S a) _
    _ ≤ 2^k * (k+1)^(S.card+U.card) := by
      rw [pow_add,← mul_assoc]
      exact Nat.mul_le_mul_right _ (weighted_limited _ _ hq)

def count (n : I → ℕ) (t : Finset I) (d : ℕ) (b : I → ℕ) (x : Fin d) :=
  ((limited (anchors n t d) (2^(shared n t d b).card)).map fun a =>
    (limited (users n t d b x \ anchors n t d) (budget n t d b a x)).length).sum

theorem work (n : I → ℕ) (t : Finset I) (b : I → ℕ) (x : Fin d) :
    let k := (shared n t d b).card + (privateEdges n t d b x).card
    count n t d b x ≤ 2^k * (k+1)^t.card := by
  let S := anchors n t d
  let U := users n t d b x \ S
  have hh : S.card + U.card ≤ t.card := by
    have hu : Disjoint S U := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi
    rw [← card_union_of_disjoint hu]
    apply card_le_card
    exact union_subset (filter_subset _ _) (sdiff_subset.trans (filter_subset _ _))
  let k := (shared n t d b).card + (privateEdges n t d b x).card
  have hq : 2^(shared n t d b).card ≤ 2^k :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  exact (aggregate S U (Nat.two_pow_pos _) hq).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hh))

theorem total_edges (hn : ∀ i, 0 < n i) (t : Finset I) (d : ℕ) (b : I → ℕ) :
    (shared n t d b).card + ∑ x : Fin d, (privateEdges n t d b x).card ≤
      (Compact.pairs (rest n d) t).card := by
  have hd : Set.PairwiseDisjoint (univ : Finset (Fin d)) (privateEdges n t d b) := by
    intro x _ y _ h
    apply disjoint_left.mpr
    intro e he hf
    exact (mem_filter.mp he).2.1 (repeats hn (mem_filter.mp he).1 (mem_filter.mp hf).1 h).1
  have he : Disjoint (shared n t d b) (univ.biUnion (privateEdges n t d b)) := by
    apply disjoint_left.mpr
    intro e he hf
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hf
    exact disjoint_left.mp (shared_disjoint n t d b x) he hx
  rw [← card_biUnion hd,← card_union_of_disjoint he]
  apply card_le_card
  intro e hh
  rcases mem_union.mp hh with hl|hr
  · obtain ⟨x,_,h⟩ := mem_biUnion.mp (mem_filter.mp hl).1
    exact original h
  · obtain ⟨x,_,h⟩ := mem_biUnion.mp hr
    exact original (mem_filter.mp h).1

end Frontier.Hybrid
