import Frontier.Paths.Distribution

/-! The exact quotient of pins for the entire feasible response
set. The path tests also distinguish any two different distributions. -/
namespace Frontier.Paths
open Finset Peel Conflict
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c x y : I → ℕ} {S T U V W : Finset I}
variable {E F H K : Edges I} {i j k u v : I} {d e f : ℕ}
variable [Fintype I]

def responses (n : I → ℕ) (E : Edges I) (S : Finset I) (a : I → ℕ) :=
  {H | ∃ x, Fixed S a x ∧ outcome n E x = H}

theorem mem_responses (hn : ∀ i, 0 < n i) :
    H ∈ responses n E S a ↔ 0 < multiplicity n E S a H := by
  rw [multiplicity,card_pos]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,mem_filter.mpr ⟨mem_univ _,hx.pin hn,by
      rw [outcome,outcome,Conflict.same (clip_mod hn x)]⟩⟩
  rintro ⟨z,hz⟩
  obtain ⟨_,ha,hg⟩ := mem_filter.mp hz
  exact ⟨_,reset_fixed _ _ z,by rw [outcome,ha.graph_eq]; exact hg⟩

theorem included (hf : F ⊆ E) :
    (∃ x, Fixed S a x ∧ F ⊆ graph n x) ↔ ∃ H ∈ responses n E S a, F ⊆ H := by
  constructor
  · rintro ⟨x,hx,hg⟩
    exact ⟨_,⟨x,hx,rfl⟩,subset_inter hf hg⟩
  rintro ⟨_,⟨x,hx,rfl⟩,hh⟩
  exact ⟨x,hx,hh.trans inter_subset_right⟩

theorem criterion (hn : ∀ i, 0 < n i) :
    Test n E S a b ↔ responses n E S a = responses n E S b := by
  constructor
  · intro h
    ext H
    rw [mem_responses hn,mem_responses hn,h.multiplicities hn]
  intro h
  apply (test_positive hn).mpr
  intro F hf
  rw [included hf,included hf,h]

theorem distribution (hn : ∀ i, 0 < n i) :
    Test n E S a b ↔ multiplicity n E S a = multiplicity n E S b := by
  refine ⟨fun h => funext (h.multiplicities hn),?_⟩
  intro h
  apply (criterion hn).mpr
  ext H
  rw [mem_responses hn,mem_responses hn,h]

theorem Test.swap (hn : ∀ i, 0 < n i) (h : Test n E S a b) (hx : Fixed S a x) :
    ∃ y, Fixed S b y ∧ outcome n E y = outcome n E x :=
  show outcome n E x ∈ responses n E S b from (criterion hn).mp h ▸
    (show outcome n E x ∈ responses n E S a from ⟨x,hx,rfl⟩)

theorem Test.relabel (hn : ∀ i, 0 < n i) (h : Test n E S a b) :
    ∃ y, Fixed S b y ∧ outcome n E y = outcome n E a :=
  h.swap hn (fun _ _ => rfl)

theorem Test.congr (h : Test n E S a b) (ha : Fixed S a x) (hb : Fixed S b y) :
    Test n E S x y := by
  intro i hi j hj T ht d hd
  rw [ha i hi,ha j hj,hb i hi,hb j hj]
  exact h i hi j hj T ht d hd

end
end Frontier.Paths
