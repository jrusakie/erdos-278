import Frontier.Bags.Graft

/-! Recursively attach a leaf at the first adequate bag. -/
namespace Frontier.Bags
open Finset Sieve
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c : I → ℕ} {S A B U V : Finset I}
variable {F K : Finset (Finset I)} {i j : I} {d r p q t h w : ℕ}
open Frontier.Bags.Tree
variable {T L R : Tree I} {G : Peel.Edges I}
variable {Y Z : Tree I}

def plant (U A : Finset I) (F : Finset (Finset I)) : Tree I → Tree I
  | tip S K => join S (tip S K) (tip A F)
  | join S L R =>
    if U ⊆ S then join S (join S L R) (tip A F)
    else if containsSet U L then join S (plant U A F L) R else join S (plant U A F R) L

theorem above (ht : Valid (join S L R)) (ht' : Graft L (tip A F) Y)
    (hu : containsSet U L) (hd : Disjoint (terms (join S L R)) F)
    (ha : scope (join S L R) ∩ A ⊆ U) :
    Graft (join S L R) (tip A F) (join S Y R) := by
  have hm (i : I) (hi : i ∈ scope Y) (hb : i ∈ scope (join S L R)) : i ∈ scope L := by
    rw [ht'.span] at hi
    exact (mem_union.mp hi).elim id (fun h => in_scope hu (ha (mem_inter.mpr ⟨hb,h⟩)))
  have hlo : S ⊆ scope (join S L R) := subset_union_left
  have hro : scope R ⊆ scope (join S L R) := subset_union_right.trans subset_union_right
  have he : scope Y ∩ scope R ⊆ S := by
    intro i hi
    obtain ⟨hx,hy⟩ := mem_inter.mp hi
    exact ht.2.2.2.1 (mem_inter.mpr ⟨hm i hx (hro hy),hy⟩)
  have hl : S ∩ scope Y ⊆ bag Y := by
    rw [ht'.root]
    intro i hi
    obtain ⟨hx,hy⟩ := mem_inter.mp hi
    exact ht.2.2.2.2.1 (mem_inter.mpr ⟨hx,hm i hy (hlo hx)⟩)
  have hg : Disjoint (terms Y) (terms R) := by
    rw [ht'.allTerms,disjoint_union_left]
    exact ⟨ht.2.2.1,(Disjoint.mono_left (show terms R ⊆ terms (join S L R) from
      subset_union_right) hd).symm⟩
  refine ⟨⟨ht'.ok,ht.2.1,hg,he,hl,ht.2.2.2.2.2⟩,rfl,?_,?_,?_,?_,?_⟩
  · simp only [scope,ht'.span,union_assoc,union_comm,union_left_comm]
  · simp only [terms,ht'.allTerms,union_assoc,union_comm]
  · simp only [width,ht'.size]; omega
  · simp only [nodes,ht'.count]; omega
  intro V
  simp only [containsSet,ht'.sets]; tauto

theorem planted (ht : Valid T) (hu : containsSet U T) (hd : Disjoint (terms T) F)
    (hf : ∀ V ∈ F, V ⊆ A) (ha : scope T ∩ A ⊆ U) :
    Graft T (tip A F) (plant U A F T) := by
  induction T with
  | tip S K =>
    rw [plant]
    exact direct ht hu hd hf ha
  | join S L R hl hr =>
    rw [plant]
    split
    next hb => exact direct ht hb hd hf ha
    next hb =>
      split
      next hv =>
        have hg := hl ht.1 hv (Disjoint.mono_left subset_union_left hd)
          ((inter_subset_inter (subset_union_left.trans subset_union_right) Subset.rfl).trans ha)
        exact above ht hg hv hd ha
      next hv =>
        have hg := ((hu.resolve_left hb).resolve_left hv)
        have hk := hr ht.2.1 hg (Disjoint.mono_left subset_union_right hd)
          ((inter_subset_inter (subset_union_right.trans subset_union_right) Subset.rfl).trans ha)
        have hd' : Disjoint (terms (join S R L)) F := by
          rw [terms,union_comm]; exact hd
        have ha' : scope (join S R L) ∩ A ⊆ U := by
          rw [scope,union_comm (scope R)]; exact ha
        exact (above (flipped ht) hk hg hd' ha').flip

end
end Frontier.Bags
