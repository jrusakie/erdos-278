import Frontier.Paths.Lookup
import Frontier.Bags.Count

/-! At the numerical pass every join may use the coarser keys.
The winning number is independent of tie-breaking. Reconstruction
can use the uniform queries against the very same tables. -/
namespace Frontier.Paths
open Finset Peel Conflict
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c x y : I → ℕ} {S T U V W : Finset I}
variable {E F H K : Edges I} {i j k u v : I} {d e f : ℕ}
open Bags Sieve
open Frontier.Bags.Tree
variable [Fintype I] {D : Bags.Tree I} {r h q : ℕ} {𝒞 : Finset (Finset I)}
variable {R : Rule I}

def table (R : Rule I) (n : I → ℕ) (r h : ℕ) : Bags.Tree I → List (Item I)
  | Bags.Tree.tip S F => (Bags.generate S r h).map fun a => (a,sumOn n a F)
  | Bags.Tree.join S L M =>
    let X := table R n r h L
    let Y := table R n r h M
    (Bags.generate S r h).map fun a =>
      (a,(lookup R n (comparisons (terms L)) (S ∩ bag L) a X).2 +
         (lookup R n (comparisons (terms M)) (S ∩ bag M) a Y).2)

theorem table_eq (hn : ∀ i, 0 < n i) (hr : Admissible R)
    (ht : Valid D) (hf : Fits n (Sieve.alphabet r h) (terms D)) :
    table R n r h D = Bags.grid n r h D := by
  induction D with
  | tip S F => rfl
  | join S L M hl hm =>
    have hu := hf.restrict (show terms L ⊆ terms (join S L M) from subset_union_left)
    have hv := hf.restrict (show terms M ⊆ terms (join S L M) from subset_union_right)
    simp only [table,Bags.grid,hl ht.1 hu,hm ht.2.1 hv]
    apply congrArg (fun f => (Bags.generate S r h).map f)
    funext a
    rw [lookup_eq hn hr ht.1 hu inter_subset_right,lookup_eq hn hr ht.2.1 hv inter_subset_right]
    rfl

def volume (R : Rule I) (n : I → ℕ) (D : Bags.Tree I) :=
  let X := table R n (2*width D) (depthBound (Fintype.card I) (width D)) D
  (lookup R n (comparisons (terms D)) ∅ (fun _ => 0) X).2.toNat

theorem volume_eq (hn : ∀ i, 0 < n i) (hr : Admissible R) (ht : Ready n D) :
    volume R n D = Bags.volume n D := by
  have hf := enough hn ht.1 ht.2
  dsimp only [volume]
  rw [table_eq hn hr ht.1 hf,lookup_eq hn hr ht.1 hf (empty_subset _)]
  rfl

theorem answer (hn : ∀ i, 0 < n i) (hr : Admissible R) (ht : Ready n D) :
    (∀ a, count n a ≤ volume R n D) ∧
    count n (fun i => (output n D i : ℤ)) = volume R n D ∧ (∀ i, output n D i < n i) := by
  rw [volume_eq hn hr ht]
  exact ⟨Bags.bound hn ht,Bags.covered hn ht,(Bags.witness hn ht).1⟩

end
end Frontier.Paths
