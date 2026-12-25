import Frontier.Compact.Constraints
import Frontier.Compact.Bridge

/-! Comparison is applied only to actual placements. A path of
intermediate graphs, which may well not be attainable, is unnecessary. -/
namespace Frontier.Compact
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {n a b : I → ℕ} {s : Finset I}

theorem transfer (hn : ∀ i, 0 < n i) (h : Nested n s a b) :
    (area n s b).card ≤ (area n s a).card := by
  let q := spanOf n s
  let A := area n s a
  let B := area n s b
  obtain ⟨R,hr⟩ := code q (span_pos hn _)
  obtain ⟨Y,hY⟩ := transport hn h
  have hh (y : ℕ) (hy : y ∈ B) : ∃ x, ∃ i ∈ s, x = a i ∧ y ≡ b i [MOD n i] := by
    obtain ⟨i,hi,hy⟩ := (in_area.mp hy).2
    exact ⟨a i,i,hi,rfl,hy⟩
  choose! X hX using hh
  let L (x : ↥A) := vec R x.val (Y x.val)
  let U (y : ↥B) := vec R (X y.val) y.val
  have hu : LinearIndependent ℚ U := right_independent hr B (filter_subset _ _) X
  have hl : span ℚ (Set.range U) ≤ span ℚ (Set.range L) := by
    apply span_le.mpr
    rintro _ ⟨y,rfl⟩
    obtain ⟨i,hi,hx,hy⟩ := hX y.val y.property
    let T := Points.fibre (range q) (n i) (a i)
    have ht : T ⊆ range q := filter_subset _ _
    have ha (x) (hx : x ∈ T) : x ≡ a i [MOD n i] := (mem_filter.mp hx).2
    have hc : T.card = q / n i := by
      unfold T Points.fibre
      rw [card_filter]
      exact constant_project (dvd_lcm hi) (Nat.mod_lt _ (hn _))
    have hmem := within_span hr (dvd_lcm hi) T ht hc Y
      (fun x hx => ⟨ha x hx,hY x i hi (ha x hx)⟩) (X y.val) y.val
      (by rw [hx]) hy
    apply (Submodule.span_mono _ : _ ≤ span ℚ (Set.range L)) hmem
    rintro _ ⟨x,rfl⟩
    have hm : x.val ∈ A :=
      in_area.mpr ⟨mem_range.mp (ht x.property),i,hi,ha _ x.property⟩
    exact ⟨⟨x.val,hm⟩,rfl⟩
  have := Module.Finite.span_of_finite ℚ (Set.finite_range L)
  have hc := (Submodule.finrank_mono hl).trans (finrank_range_le_card L)
  rw [finrank_span_eq_card hu,Fintype.card_coe,Fintype.card_coe] at hc
  exact hc

theorem monotone (hn : ∀ i, 0 < n i) (h : Nested n s a b) :
    (clear n s a).card ≤ (clear n s b).card := by
  have hh := transfer hn h
  have h₁ := total_area n s a
  have h₂ := total_area n s b
  omega

end
end Frontier.Compact
