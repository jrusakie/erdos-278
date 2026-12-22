import Erdos278.Congruences

/-!
# An exact formula for the maximum in Erdős problem 278

The formula solely uses the moduli. It has no feasibility or optimization
step. Its integer logarithm is taken after evaluating a sum of rational
numbers. This file also derives the distribution on a full period, and
the equal-residue minimum, using the same definitions of density.
-/

noncomputable section
open scoped Classical
open Filter Finset
namespace Erdos278
variable {I : Type*} [Fintype I]

def sizes (n : I → ℕ) (j : Place (period n)) : ℕ := j.fst.val

theorem sizes_eq (n : I → ℕ) :
    sizes n = fun j : Place (period n) => Fintype.card (Alphabet j) := by
  funext j
  exact (Fintype.card_fin j.fst.val).symm

/-- An arithmetic expression with the incidence data of the prime powers
in n as its input. -/
def answer (n : I → ℕ) : ℝ :=
  (maximumFormula (supports n) (sizes n) : ℝ) / period n

/-- Each tuple is counted using arbitrary representatives in one period. -/
theorem period_spectrum (n : I → ℕ) (hn : ∀ i, 0 < n i) {q : ℚ} (hq : q ≠ 0) :
    spectrum (supports n) (sizes n) q =
      ∑ a : I → Fin (period n), q ^ countBelow (hit n (fun i => (a i).val)) (period n) := by
  rw [sizes_eq, spectrum_eq_sum (D := Alphabet (L := period n)) _ hq]
  symm
  let e := Equiv.arrowCongr (Equiv.refl I) (encodeEquiv (period_ne hn))
  refine @Fintype.sum_equiv _ _ ℚ ?_ ?_ _ e ?_ ?_ ?_
  intro a
  rw [count_eq_volume hn]
  have hw : toWords n (fun i => (a i).val) = e a := by
    funext i
    exact letters_nat (a i)
  rw [hw]

theorem greatest_density (n : I → ℕ) (hn : ∀ i, 0 < n i) :
    IsGreatest (Set.range (density n)) (answer n) := by
  unfold answer
  rw [sizes_eq n]
  obtain ⟨⟨b, hb⟩, hmax⟩ := maximum_exact (D := Alphabet (L := period n)) (supports n)
  obtain ⟨a, ha⟩ := toWords_surjective hn b
  dsimp only at hb
  constructor
  · refine ⟨a, ?_⟩
    unfold density
    rw [count_eq_volume hn a, ha, hb]
  · rintro _ ⟨c, rfl⟩
    unfold density
    rw [count_eq_volume hn c]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (hmax ⟨toWords n c, rfl⟩)) (Nat.cast_nonneg _)

/-- The greatest natural density of a union of one residue class per
positive modulus, allowing arbitrary integer residues. -/
theorem erdos_278_max (n : I → ℕ) (hn : ∀ i, 0 < n i) :
    (∀ a : I → ℤ, HasDensity (hit n a) (density n a)) ∧
    IsGreatest {δ : ℝ | ∃ a : I → ℤ, HasDensity (hit n a) δ} (answer n) := by
  refine ⟨density_is_limit hn, ?_⟩
  have he : {δ : ℝ | ∃ a : I → ℤ, HasDensity (hit n a) δ} = Set.range (density n) := by
    ext δ
    constructor
    · rintro ⟨a, h⟩
      exact ⟨a, tendsto_nhds_unique (density_is_limit hn a) h⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, density_is_limit hn a⟩
  rw [he]
  exact greatest_density n hn

/-- The equal-residue minimum of Rogers and Simpson. -/
theorem aligned_le (n : I → ℕ) (hn : ∀ i, 0 < n i) (a : I → ℤ) (c : ℤ) :
    density n (fun _ => c) ≤ density n a := by
  unfold density
  rw [count_eq_volume hn, count_eq_volume hn]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  exact aligned_minimum (supports n) (toWords n a) (letters (period n) c)

end Erdos278
