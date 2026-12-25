import Frontier.Bags.Plant

/-! Elimination uses the filled graph to build bags and the
original graph to decide which summands to place in them. -/
namespace Frontier.Bags
open Finset Sieve
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c : I → ℕ} {S A B U V : Finset I}
variable {F K : Finset (Finset I)} {i j : I} {d r p q t h w : ℕ}
open Frontier.Bags.Tree
variable {T L R : Tree I} {G : Peel.Edges I}
variable {Y Z : Tree I}
open Peel
variable {H : Edges I}

def within (G : Edges I) (S : Finset I) :=
  S.powerset.filter fun A => A.Nonempty ∧ A.offDiag ⊆ G

def takeAt (G : Edges I) (i : I) (U : Finset I) :=
  (within G (insert i U)).filter fun V => i ∈ V

def links (H : Edges I) (i : I) (S : Finset I) := S.filter fun j => (i,j) ∈ H

def fill (H : Edges I) (U : Finset I) := H ∪ U.offDiag

def build (G : Edges I) : Edges I → List I → Tree I
  | _, [] => tip ∅ ∅
  | H, i::l =>
    let U := links H i l.toFinset
    plant U (insert i U) (takeAt G i U) (build G (fill H U) l)

def induced : Edges I → List I → ℕ
  | _, [] => 0
  | H, i::l =>
    let U := links H i l.toFinset
    max U.card (induced (fill H U) l)

theorem inside : A ∈ within G S ↔ A ⊆ S ∧ A.Nonempty ∧ A.offDiag ⊆ G := by
  rw [within,mem_filter,mem_powerset]

theorem links_sub (H : Edges I) (i : I) (S : Finset I) : links H i S ⊆ S := filter_subset _ _

theorem internal (he : A ⊆ insert i S) (hg : A.offDiag ⊆ H) (hi : i ∈ A) :
    A ⊆ insert i (links H i S) := by
  intro j hj
  by_cases hh : j=i
  · exact mem_insert.mpr (Or.inl hh)
  exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_insert.mp (he hj)).resolve_left hh,
    hg (mem_offDiag.mpr ⟨hi,hj,Ne.symm hh⟩)⟩)

theorem separates (hi : i ∉ S) (U : Finset I) (G : Edges I) :
    Disjoint (within G S) (takeAt G i U) := by
  exact disjoint_left.mpr fun _ h h' => hi ((inside.mp h).1 (mem_filter.mp h').2)

theorem collected (i : I) (S : Finset I) (hh : G ⊆ H) :
    within G S ∪ takeAt G i (links H i S) = within G (insert i S) := by
  ext A
  constructor
  · intro hm
    rcases mem_union.mp hm with ha|ha
    · obtain ⟨he,hg⟩ := inside.mp ha
      exact inside.mpr ⟨he.trans (subset_insert _ _),hg⟩
    obtain ⟨he,hg⟩ := inside.mp (mem_filter.mp ha).1
    exact inside.mpr ⟨he.trans (insert_subset_insert i (links_sub _ _ _)),hg⟩
  intro hm
  obtain ⟨he,hg,hk⟩ := inside.mp hm
  by_cases hi : i ∈ A
  · exact mem_union_right _ (mem_filter.mpr
      ⟨inside.mpr ⟨internal he (hk.trans hh) hi,hg,hk⟩,hi⟩)
  exact mem_union_left _ (inside.mpr
    ⟨fun j hj => (mem_insert.mp (he hj)).resolve_left (by rintro rfl; exact hi hj),hg,hk⟩)

theorem all_later (H : Edges I) (S : Finset I) (i : I) :
    S ∪ insert i (links H i S) = insert i S := by
  rw [union_insert,union_eq_left.mpr (links_sub _ _ _)]

end
end Frontier.Bags
