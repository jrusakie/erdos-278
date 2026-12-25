import Frontier.Compact.Code
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The two reductions of the same integer minor reproduce the left and
right endpoints. This uses the comparison idea of cb4b2f8 with the
recursive arithmetic code above. -/
namespace Frontier.Compact
open Finset Submodule Module
open scoped Classical
noncomputable section

def vec (R : Array3) (x y : ℕ) : ℕ → ℚ := fun j => R x y j

variable {q n a b : ℕ} {R : Array3}

theorem minor {A : Type*} [Fintype A] (p : ℕ) [NeZero p] [Nontrivial (ZMod p)]
    (v : A → ℕ → ℤ) (f : A → ℕ)
    (h : ∀ i j, (v i (f j) : ZMod p) = if i=j then 1 else 0) :
    LinearIndependent ℚ (fun i j => (v i j : ℚ)) := by
  let M : Matrix A A ℤ := Matrix.of fun i j => v i (f j)
  have he : (Int.castRingHom (ZMod p)).mapMatrix M = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact h i j
  have hn : M.det ≠ 0 := by
    intro hz
    have hh := (Int.castRingHom (ZMod p)).map_det M
    rw [he,Matrix.det_one,hz,map_zero] at hh
    exact zero_ne_one hh
  have hu : ((Int.castRingHom ℚ).mapMatrix M).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff _ Int.cast_injective).mpr hn
  apply LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ f)
  exact Matrix.linearIndependent_rows_of_det_ne_zero hu

theorem lit {s : Finset ℕ} (hs : s ⊆ range q) (i j : ↥s) :
    i.val ≡ j.val [MOD q] ↔ i = j :=
  ⟨fun h => Subtype.ext (h.eq_of_lt_of_lt (mem_range.mp (hs i.property))
    (mem_range.mp (hs j.property))),fun h => h ▸ Nat.ModEq.refl _⟩

theorem left_independent (hr : Code q R) (s : Finset ℕ) (hs : s ⊆ range q) (Y : ℕ → ℕ) :
    LinearIndependent ℚ (fun i : ↥s => vec R i.val (Y i.val)) := by
  apply minor 2 (fun i : ↥s => R i.val (Y i.val)) Subtype.val
  intro i j
  by_cases h : i = j <;> simp [hr.fst,lit hs,h]

theorem right_independent (hr : Code q R) (s : Finset ℕ) (hs : s ⊆ range q) (X : ℕ → ℕ) :
    LinearIndependent ℚ (fun i : ↥s => vec R (X i.val) i.val) := by
  apply minor 3 (fun i : ↥s => R (X i.val) i.val) Subtype.val
  intro i j
  by_cases h : i = j <;> simp [hr.snd,lit hs,h]

theorem width (h : Factors q n R a b) :
    ∃ V : Fin (q/n) → ℕ → ℚ, ∀ x y, x ≡ a [MOD n] → y ≡ b [MOD n] →
      vec R x y ∈ span ℚ (Set.range V) := by
  obtain ⟨f,B,hf,hR⟩ := h
  let V (i : Fin (q/n)) (j : ℕ) : ℚ := if i.val = f j then B j else 0
  refine ⟨V,fun x y hx hy => ?_⟩
  obtain ⟨C,hC⟩ := hR _ _ hx hy
  have he : vec R x y = ∑ i : Fin (q/n), (C i.val:ℚ) • V i := by
    funext j
    rw [Finset.sum_apply,sum_eq_single (⟨f j,hf j⟩ : Fin (q/n))]
    · simp [vec,hC,V,mul_comm]
    · intro i _ hne
      have hh : i.val ≠ f j := fun h => hne (Fin.ext h)
      simp [V,hh]
    · simp
  rw [he]
  exact sum_mem fun i _ => smul_mem _ _ (subset_span (Set.mem_range_self i))

theorem within_span (hr : Code q R) (hn : n ∣ q)
    (s : Finset ℕ) (hs : s ⊆ range q) (hc : s.card = q/n)
    (Y : ℕ → ℕ) (hY : ∀ x ∈ s, x ≡ a [MOD n] ∧ Y x ≡ b [MOD n])
    (x y : ℕ) (hx : x ≡ a [MOD n]) (hy : y ≡ b [MOD n]) :
    vec R x y ∈ span ℚ (Set.range (fun i : ↥s => vec R i.val (Y i.val))) := by
  obtain ⟨V,hV⟩ := width (hr.span n hn a b)
  let A (i : ↥s) := vec R i.val (Y i.val)
  have hl : span ℚ (Set.range A) ≤ span ℚ (Set.range V) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hV _ _ (hY _ i.property).1 (hY _ i.property).2
  have he : span ℚ (Set.range A) = span ℚ (Set.range V) := by
    have := Module.Finite.span_of_finite ℚ (Set.finite_range V)
    apply Submodule.eq_of_le_of_finrank_le hl
    have ha : LinearIndependent ℚ A := left_independent hr s hs Y
    rw [finrank_span_eq_card ha,Fintype.card_coe,hc]
    exact (finrank_range_le_card V).trans_eq (Fintype.card_fin _)
  exact he.symm ▸ hV x y hx hy

end
end Frontier.Compact
