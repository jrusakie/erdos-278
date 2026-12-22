import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Comparing two image sizes by two reductions modulo primes

We use a single rational vector space. A left or right specialisation is
certified by a minor that reduces to the identity over a nontrivial ring.
-/

namespace Erdos278

open Module Submodule

variable {α β : Type*}

theorem independent_of_identity_reduction [Fintype α] {R : Type*}
    [CommRing R] [Nontrivial R] (f : α → β) (V : α → β → ℤ)
    (diag : ∀ i, (V i (f i) : R) = 1)
    (off : ∀ i j, i ≠ j → (V i (f j) : R) = 0) :
    LinearIndependent ℚ (fun i z => (V i z : ℚ)) := by
  classical
  let A : Matrix α α ℤ := Matrix.of fun i j => V i (f j)
  have he : (Int.castRingHom R).mapMatrix A = 1 := by
    ext i j
    change (V i (f j) : R) = (1 : Matrix α α R) i j
    rw [Matrix.one_apply]
    by_cases h : i = j
    · subst j
      simpa using diag i
    · simpa [h] using off i j h
  have hn : A.det ≠ 0 := by
    intro hz
    have hh := (Int.castRingHom R).map_det A
    rw [he, Matrix.det_one, hz, map_zero] at hh
    exact zero_ne_one hh
  have hq : ((Int.castRingHom ℚ).mapMatrix A).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff _ Int.cast_injective).mpr hn
  apply LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ f)
  exact Matrix.linearIndependent_rows_of_det_ne_zero hq

variable {E : Type*} [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]

theorem same_span_of_independent [Fintype α] (u v : α → E)
    (hu : LinearIndependent ℚ u)
    (inc : ∀ i, u i ∈ span ℚ (Set.range v)) :
    span ℚ (Set.range u) = span ℚ (Set.range v) := by
  classical
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact inc i
  · rw [finrank_span_eq_card hu]
    exact finrank_range_le_card v

theorem card_le_of_independent_in_span [Fintype α] [Fintype β]
    (u : α → E) (v : β → E) (hu : LinearIndependent ℚ u)
    (inc : ∀ i, u i ∈ span ℚ (Set.range v)) :
    Fintype.card α ≤ Fintype.card β := by
  classical
  have hl : span ℚ (Set.range u) ≤ span ℚ (Set.range v) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact inc i
  rw [← finrank_span_eq_card hu]
  exact (Submodule.finrank_mono hl).trans (finrank_range_le_card v)

end Erdos278
