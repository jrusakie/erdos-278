import Frontier.Hybrid.Limited

/-! No loop through the high period. Score only the active subfamily
using intersection counts from the subset formula. -/
namespace Frontier.Hybrid
open Finset
variable {I : Type*} [LinearOrder I]
variable {n b c : I → ℕ} {d : ℕ} {t : Finset I} {x y : Fin d} {e : I × I}
variable {a a' u v : I → ℕ} {S : Finset I} {q : ℕ}

def budget (n : I → ℕ) (t : Finset I) (d : ℕ) (b a : I → ℕ) (x : Fin d) :=
  2^((shared n t d b).card + (privateEdges n t d b x).card) / weight (anchors n t d) a

def score (n : I → ℕ) (t : Finset I) (d : ℕ) (b a : I → ℕ) (x : Fin d) (u : I → ℕ) :=
  Compact.volume (rest n d) (users n t d b x) (stitch (anchors n t d) a u)

def best (n : I → ℕ) (t : Finset I) (d : ℕ) (b a : I → ℕ) (x : Fin d) : I → ℕ :=
  (limited (users n t d b x \ anchors n t d) (budget n t d b a x)).foldl
    (Compact.select (score n t d b a x)) (fun _ => 0)

def reported (n : I → ℕ) (t : Finset I) (d : ℕ) (b a : I → ℕ) (x : Fin d) (u : I → ℕ) :=
  let M := spanOf (rest n d) t
  let m := spanOf (rest n d) (users n t d b x)
  M / m * (m - (score n t d b a x u).toNat)

theorem exact_count (hn : ∀ i, 0 < n i) (t : Finset I) (b a : I → ℕ) (x : Fin d) (u : I → ℕ) :
    reported n t d b a x u = cost n t d b a x u := by
  have ht : users n t d b x ⊆ t := filter_subset _ _
  have hr := Cut.positive hn d
  rw [reported,score,Compact.measure hr,Int.toNat_natCast,cost,Layered.stretch hr ht]
  rw [← Nat.eq_sub_of_add_eq (Compact.total_area _ _ _)]

theorem wins (hn : ∀ i, 0 < n i)
    (hu : u ∈ limited (users n t d b x \ anchors n t d) (budget n t d b a x)) :
    reported n t d b a x (best n t d b a x) ≤ cost n t d b a x u := by
  have he : score n t d b a x u ≤ score n t d b a x (best n t d b a x) :=
    (Compact.scan _ _ (fun _ => 0)).2 u (List.mem_cons_of_mem _ hu)
  rw [← exact_count hn,reported,reported]
  exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Int.toNat_le_toNat he) _)

def layer (n : I → ℕ) (t : Finset I) (d : ℕ) (b a : I → ℕ) (x : Fin d) : Layered.Solution I :=
  let u := best n t d b a x
  ⟨reported n t d b a x u,stitch (anchors n t d) a u⟩

theorem layer_opt (hn : ∀ i, 0 < n i) (t : Finset I) (d : ℕ) (b c : I → ℕ) :
    ∃ a ∈ limited (anchors n t d) (2^(shared n t d b).card), ∀ x : Fin d,
      (layer n t d b a x).cost ≤ Cut.gap (rest n d) t (users n t d b x) c := by
  obtain ⟨a,Y,hf,hc⟩ := compress hn t d b c
  obtain ⟨a',ha',hh⟩ := grid hn hf
  refine ⟨a',ha',fun x => ?_⟩
  obtain ⟨u,hu,he⟩ := hh x
  have hl := wins (t := t) (b := b) (a := a') (x := x) hn hu
  exact hl.trans (he.trans_le (hc x))

end Frontier.Hybrid
