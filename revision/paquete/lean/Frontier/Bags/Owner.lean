import Frontier.Bags.Tree

/-! Charge each surviving edge to an endpoint whose highest
bag contains both. This also covers nonmaximal cliques. -/
namespace Frontier.Bags
open Finset Sieve
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c : I → ℕ} {S A B U V : Finset I}
variable {F K : Finset (Finset I)} {i j : I} {d r p q t h w : ℕ}
open Frontier.Bags.Tree
variable {T L R : Tree I} {G : Peel.Edges I}

theorem right (ht : Valid (join S L R)) (hi : i ∉ S) (hr : i ∈ scope R) :
    owner (join S L R) i = owner R i := by
  have hh : i ∉ scope L := fun hl => hi (ht.2.2.2.1 (mem_inter.mpr ⟨hl,hr⟩))
  rw [owner,ite_eq_right hi,ite_eq_right hh]

theorem left (hi : i ∉ S) (hl : i ∈ scope L) :
    owner (join S L R) i = owner L i := by
  rw [owner,ite_eq_right hi,ite_eq_left hl]

theorem contains (T : Tree I) (hi : i ∈ scope T) : i ∈ owner T i := by
  induction T with
  | tip S F => exact hi
  | join S L R hl hr =>
    rw [owner]
    split
    · assumption
    next hi' =>
      split
      · exact hl (by assumption)
      next ho =>
        exact hr ((mem_union.mp ((mem_union.mp hi).resolve_left hi')).resolve_left ho)

theorem ancestor (ht : Valid T) (hu : U ∈ terms T) (hi : i ∈ U) (hj : j ∈ U)
    (hb : i ∈ bag T) : i ∈ owner T j := by
  induction T with
  | tip S F => exact hb
  | join S L R hl hr =>
    by_cases h : j ∈ S
    · rw [owner,ite_eq_left h]; exact hb
    rcases mem_union.mp hu with hm|hm
    · have ha := lives ht.1 hm
      rw [left h (ha hj)]
      exact hl ht.1 hm (ht.2.2.2.2.1 (mem_inter.mpr ⟨hb,ha hi⟩))
    have ha := lives ht.2.1 hm
    rw [right ht h (ha hj)]
    exact hr ht.2.1 hm (ht.2.2.2.2.2 (mem_inter.mpr ⟨hb,ha hi⟩))

theorem common_bag (ht : Valid T) (hu : U ∈ terms T) (hi : i ∈ U) (hj : j ∈ U) :
    i ∈ owner T j ∨ j ∈ owner T i := by
  induction T with
  | tip S F => exact Or.inl (ht _ hu hi)
  | join S L R hl hr =>
    by_cases h : i ∈ S
    · exact Or.inl (ancestor ht hu hi hj h)
    by_cases h' : j ∈ S
    · exact Or.inr (ancestor ht hu hj hi h')
    rcases mem_union.mp hu with hm|hm
    · have ha := lives ht.1 hm
      rw [left h (ha hi),left h' (ha hj)]
      exact hl ht.1 hm
    have ha := lives ht.2.1 hm
    rw [right ht h (ha hi),right ht h' (ha hj)]
    exact hr ht.2.1 hm

def arcs (T : Tree I) (i : I) := if i ∈ scope T then (owner T i).erase i else ∅

theorem charges (ht : Valid T) (hu : U ∈ terms T) (hi : i ∈ U) (hj : j ∈ U) (he : i ≠ j) :
    j ∈ arcs T i ∨ i ∈ arcs T j := by
  have hh := lives ht hu
  rw [arcs,arcs,ite_eq_left (hh hi),ite_eq_left (hh hj)]
  exact (common_bag ht hu hj hi).imp (fun h => Finset.mem_erase.mpr ⟨he.symm,h⟩)
    (fun h => Finset.mem_erase.mpr ⟨he,h⟩)

theorem few (ht : Small w T) (i : I) : (arcs T i).card ≤ w := by
  rw [arcs]
  split
  next hi =>
    rw [card_erase_of_mem (contains T hi)]
    have := owned ht i
    omega
  rw [card_empty]
  exact Nat.zero_le _

end
end Frontier.Bags
