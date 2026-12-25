import Frontier.Route.Flip

/-! Enter all meetings across a previously empty rectangle, one row at a
time. Only the terminal mask has to come from a placement. -/
namespace Frontier.Route
open Finset
open scoped Classical
noncomputable section
variable {I : Type*} {n a : I → ℕ} {G : Mask I} {U V S : Finset I} {i j : I}

def cut (G : Mask I) (U V : Finset I) : Mask I :=
  fun i j => G i j ∧ ¬(i ∈ U ∧ j ∈ V ∨ j ∈ U ∧ i ∈ V)

theorem cut_symm (h : ∀ i j, G i j ↔ G j i) (U V : Finset I) (i j : I) :
    cut G U V i j ↔ cut G U V j i := by
  rw [cut,cut,h i j,or_comm]

theorem symmetric (n a : I → ℕ) (i j : I) : graph n a i j ↔ graph n a j i := by
  unfold graph
  rw [Nat.gcd_comm]
  exact ⟨fun h => h.symm,fun h => h.symm⟩

theorem new_pair (G : Mask I) (S : Finset I) (i j : I) :
    Missing (cut G {i} (insert j S)) (cut G {i} S) i j := by
  intro x y
  simp only [cut,mem_singleton,mem_insert]
  tauto

variable [Fintype I]

theorem restricted (hj : j ∈ V) (G : Mask I) (t : Finset I) (hi' : i ∈ t) (hj' : j ∈ t) :
    Clique (cut (cut G U V) {i} S) t ↔ t ⊆ univ \ (U ∪ S) ∧ Clique G t := by
  constructor
  · intro hc
    refine ⟨fun x hx => mem_sdiff.mpr ⟨mem_univ _,?_⟩,fun x hx y hy => (hc x hx y hy).1.1⟩
    intro he
    rcases mem_union.mp he with h|h
    · exact (hc x hx _ hj').1.2 (.inl ⟨h,hj⟩)
    · exact (hc _ hi' x hx).2 (.inl ⟨mem_singleton_self _,h⟩)
  · rintro ⟨h,hc⟩ x hx y hy
    have hh := (mem_sdiff.mp (h hx)).2
    have hh' := (mem_sdiff.mp (h hy)).2
    simp only [mem_union] at hh hh'
    unfold cut
    exact ⟨⟨hc x hx y hy,by tauto⟩,by tauto⟩

theorem strip_row (hn : ∀ i, 0 < n i) (a : I → ℕ) (U : Finset I) (hi : i ∉ V) (hS : S ⊆ V) :
    Path n (cut (cut (graph n a) U V) {i} S) (cut (graph n a) U V) := by
  induction S using Finset.induction_on with
  | empty =>
    have he (G : Mask I) : cut G {i} ∅ = G := by funext x y; simp [cut]
    rw [he]
  | @insert j S _ ih =>
    obtain ⟨hj,hS⟩ := insert_subset_iff.mp hS
    have hij : i ≠ j := by rintro rfl; exact hi hj
    have hs := cut_symm (cut_symm (symmetric n a) U V) {i} S i j
    exact (advance hn hij (new_pair _ _ _ _) hs (restricted hj (graph n a))).trans (ih hS)

theorem rectangle (hn : ∀ i, 0 < n i) (a : I → ℕ) (h : Disjoint U V) :
    Path n (cut (graph n a) U V) (graph n a) := by
  induction U using Finset.induction_on with
  | empty =>
    have he (G : Mask I) : cut G ∅ V = G := by funext x y; simp [cut]
    rw [he]
  | @insert i U _ ih =>
    obtain ⟨hi,h⟩ := disjoint_insert_left.mp h
    have he (G : Mask I) : cut G (insert i U) V = cut (cut G U V) {i} V := by
      funext x y
      simp only [cut,mem_insert,mem_singleton]
      apply propext
      tauto
    rw [he]
    exact (strip_row hn a U hi (Subset.refl V)).trans (ih h)

end
end Frontier.Route
