import Frontier.Route.Score

/-! A local test for a justified change of one Boolean entry. -/
namespace Frontier.Route
open Finset
open scoped Classical
noncomputable section
variable {I : Type*} {i j : I} {F G : Mask I}

def Missing (F G : Mask I) (i j : I) :=
  ∀ x y, F x y ↔ G x y ∧ ¬(x=i ∧ y=j ∨ x=j ∧ y=i)

theorem Missing.cliques (h : Missing F G i j) (t : Finset I) :
    Clique F t ↔ Clique G t ∧ ¬(i ∈ t ∧ j ∈ t) := by
  constructor
  · intro hc
    exact ⟨fun x hx y hy => ((h x y).mp (hc _ hx _ hy)).1,
      fun ⟨hi,hj⟩ => ((h i j).mp (hc _ hi _ hj)).2 (.inl ⟨rfl,rfl⟩)⟩
  · rintro ⟨hc,hm⟩ x hx y hy
    refine (h x y).mpr ⟨hc _ hx _ hy,?_⟩
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact hm ⟨hx,hy⟩
    · exact hm ⟨hy,hx⟩

variable [Fintype I] {n a : I → ℕ} {W : Finset I}

def Step (n : I → ℕ) (F G : Mask I) :=
  score n univ G ≤ score n univ F ∧
  ∃ i j, i ≠ j ∧ G i j ∧ G j i ∧ Missing F G i j

abbrev Path (n : I → ℕ) := Relation.ReflTransGen (Step n)

theorem change (h : Missing F G i j)
    (hl : ∀ t : Finset I, i ∈ t → j ∈ t → (Clique G t ↔ t ⊆ W ∧ Clique (graph n a) t)) :
    score n univ G + score n (W.erase i) (graph n a) + score n (W.erase j) (graph n a) =
      score n univ F + score n W (graph n a) + score n ((W.erase i).erase j) (graph n a) := by
  unfold score
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  simp only [subset_univ,true_and,h.cliques,subset_erase]
  by_cases hi : i ∈ t <;> by_cases hj : j ∈ t
  · simp [hi,hj,hl t hi hj]
  · simp [hi,hj]
  · simp [hi,hj]
  · simp [hi,hj]

theorem advance (hn : ∀ i, 0 < n i) (hij : i ≠ j) (h : Missing F G i j)
    (hs : G i j ↔ G j i)
    (hl : ∀ t : Finset I, i ∈ t → j ∈ t → (Clique G t ↔ t ⊆ W ∧ Clique (graph n a) t)) :
    Path n F G := by
  by_cases hg : G i j
  · have := change h hl
    have := submodular hn a W hij
    exact Relation.ReflTransGen.single ⟨by omega,i,j,hij,hg,hs.mp hg,h⟩
  · have he : F = G := by
      funext x y
      apply propext
      rw [h]
      refine and_iff_left_of_imp ?_
      rintro hh (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact hg hh
      · exact hg (hs.mpr hh)
    rw [he]

end
end Frontier.Route
