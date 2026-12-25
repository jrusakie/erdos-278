import Frontier.Bags.Size

/-! A binary tree of bags. Leaves own disjoint lists of clique
contributions. Row sets, unlike the lists of terms, may overlap. -/
namespace Frontier.Bags
open Finset Sieve
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c : I → ℕ} {S A B U V : Finset I}
variable {F K : Finset (Finset I)} {i j : I} {d r p q t h w : ℕ}

inductive Tree (I : Type*) where
  | tip (S : Finset I) (F : Finset (Finset I))
  | join (S : Finset I) (l r : Tree I)

open Frontier.Bags.Tree

def bag : Tree I → Finset I
  | tip S _ | join S _ _ => S

def scope : Tree I → Finset I
  | tip S _ => S
  | join S L R => S ∪ (scope L ∪ scope R)

def terms : Tree I → Finset (Finset I)
  | tip _ F => F
  | join _ L R => terms L ∪ terms R

def Valid : Tree I → Prop
  | tip S F => ∀ A ∈ F, A ⊆ S
  | join S L R => Valid L ∧ Valid R ∧ Disjoint (terms L) (terms R) ∧
      scope L ∩ scope R ⊆ S ∧ S ∩ scope L ⊆ bag L ∧ S ∩ scope R ⊆ bag R

def Small (w : ℕ) : Tree I → Prop
  | tip S _ => S.card ≤ w+1
  | join S L R => S.card ≤ w+1 ∧ Small w L ∧ Small w R

def width : Tree I → ℕ
  | tip S _ => S.card - 1
  | join S L R => max (S.card-1) (max (width L) (width R))

variable {T L R : Tree I}

theorem sized (T : Tree I) (w : ℕ) : Small w T ↔ width T ≤ w := by
  induction T with
  | tip S F => rw [Small,width]; omega
  | join S L R hl hr =>
    rw [Small,width,hl,hr,max_le_iff,max_le_iff]
    omega

theorem bag_sub (T : Tree I) : bag T ⊆ scope T := by
  cases T with
  | tip => exact Subset.rfl
  | join => exact subset_union_left

theorem size_bag (h : Small w T) : (bag T).card ≤ w+1 := by
  cases T with
  | tip => exact h
  | join => exact h.1

theorem lives (ht : Valid T) (hu : U ∈ terms T) : U ⊆ scope T := by
  induction T with
  | tip S F => exact ht U hu
  | join S L R hl hr =>
    rcases mem_union.mp hu with hm|hm
    · exact (hl ht.1 hm).trans (subset_union_left.trans subset_union_right)
    exact (hr ht.2.1 hm).trans (subset_union_right.trans subset_union_right)

def owner : Tree I → I → Finset I
  | tip S _, _ => S
  | join S L R, i =>
    if i ∈ S then S else if i ∈ scope L then owner L i else owner R i

theorem owned (ht : Small w T) (i : I) : (owner T i).card ≤ w+1 := by
  induction T with
  | tip S F => exact ht
  | join S L R hl hr =>
    rw [owner]
    split
    · exact ht.1
    split
    · exact hl ht.2.1
    exact hr ht.2.2

end
end Frontier.Bags
