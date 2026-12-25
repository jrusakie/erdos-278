import Frontier.Bags.Tree

/-! Add a new leaf at a bag containing its interface. A binary
join with a copy of the old bag keeps the degree of the tree small. -/
namespace Frontier.Bags
open Finset Sieve
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c : I → ℕ} {S A B U V : Finset I}
variable {F K : Finset (Finset I)} {i j : I} {d r p q t h w : ℕ}
open Frontier.Bags.Tree
variable {T L R : Tree I} {G : Peel.Edges I}
variable {Y Z : Tree I}

def containsSet (U : Finset I) : Tree I → Prop
  | tip S _ => U ⊆ S
  | join S L R => U ⊆ S ∨ containsSet U L ∨ containsSet U R

def nodes : Tree I → ℕ
  | tip _ _ => 1
  | join _ L R => nodes L + nodes R + 1

structure Graft (T Z Y : Tree I) : Prop where
  ok : Valid Y
  root : bag Y = bag T
  span : scope Y = scope T ∪ scope Z
  allTerms : terms Y = terms T ∪ terms Z
  size : width Y = max (width T) (width Z)
  count : nodes Y = nodes T + nodes Z + 1
  sets : ∀ U, containsSet U Y ↔ containsSet U T ∨ containsSet U Z

theorem in_root (he : U ⊆ bag T) : containsSet U T := by
  cases T with
  | tip => exact he
  | join => exact Or.inl he

theorem in_scope (hu : containsSet U T) : U ⊆ scope T := by
  induction T with
  | tip => exact hu
  | join S L R hl hr =>
    rcases hu with h|h|h
    · exact h.trans subset_union_left
    · exact (hl h).trans (subset_union_left.trans subset_union_right)
    exact (hr h).trans (subset_union_right.trans subset_union_right)

theorem direct (ht : Valid T) (hu : U ⊆ bag T) (hd : Disjoint (terms T) F)
    (hf : ∀ V ∈ F, V ⊆ A) (ha : scope T ∩ A ⊆ U) :
    Graft T (tip A F) (join (bag T) T (tip A F)) := by
  refine ⟨⟨ht,hf,hd,ha.trans hu,inter_subset_left,inter_subset_right⟩,
    rfl,?_,rfl,?_,rfl,?_⟩
  · exact union_eq_right.mpr ((bag_sub T).trans subset_union_left)
  · have hh := size_bag ((sized T (width T)).mpr le_rfl)
    exact max_eq_right ((show (bag T).card - 1 ≤ width T by omega).trans (le_max_left _ _))
  intro V
  rw [containsSet]
  exact ⟨fun h => h.elim (fun hv => Or.inl (in_root hv)) id,Or.inr⟩

theorem flipped (ht : Valid (join S L R)) : Valid (join S R L) :=
  ⟨ht.2.1,ht.1,ht.2.2.1.symm,by rw [inter_comm]; exact ht.2.2.2.1,
    ht.2.2.2.2.2,ht.2.2.2.2.1⟩

theorem Graft.flip (ha : Graft (join S R L) Z Y) : Graft (join S L R) Z Y := by
  refine ⟨ha.ok,ha.root,?_,?_,?_,?_,?_⟩
  · rw [ha.span,scope,scope,union_comm (scope R) (scope L)]
  · rw [ha.allTerms,terms,terms,union_comm (terms R) (terms L)]
  · rw [ha.size,width,width,max_comm (width R) (width L)]
  · rw [ha.count,nodes,nodes,Nat.add_comm (nodes R) (nodes L)]
  intro V
  rw [ha.sets,containsSet,containsSet]
  tauto

end
end Frontier.Bags
