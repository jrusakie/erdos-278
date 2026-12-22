import Erdos278.Density

/-!
# From words back to the original congruences

Residues are arbitrary integers. The density is computed along the
nonnegative integers. No distinctness or coprimality hypotheses are used.
-/

noncomputable section
open scoped Classical
open Finset
namespace Erdos278

def letters (L : ℕ) (a : ℤ) := encode L (a % (L : ℤ)).toNat

theorem letters_nat {L : ℕ} (x : Fin L) : letters L x.val = encode L x.val := by
  have hx : (x.val : ℤ) < L := by exact_mod_cast x.isLt
  simp [letters, Int.emod_eq_of_lt (Int.natCast_nonneg _) hx]

theorem letters_surjective {L : ℕ} (hL : L ≠ 0) : Function.Surjective (letters L) := by
  intro z
  obtain ⟨x, hx⟩ := (encodeEquiv hL).surjective z
  exact ⟨x.val, (letters_nat x).trans hx⟩

theorem modEq_iff_letters {L n : ℕ} (hL : L ≠ 0) (hn : n ∣ L) (x : ℕ) (a : ℤ) :
    (x : ℤ) ≡ a [ZMOD n] ↔ encode L x ∈ cylinder (support L n) (letters L a) := by
  have hL' : (L : ℤ) ≠ 0 := by exact_mod_cast hL
  have hv : (n : ℤ) ∣ L := by exact_mod_cast hn
  have ha : ((a % (L : ℤ)).toNat : ℤ) ≡ a [ZMOD n] := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg a hL')]
    exact Int.ModEq.of_dvd hv (Int.emod_emod _ _)
  unfold letters
  rw [← modEq_iff_digits hL hn, ← Int.natCast_modEq_iff]
  exact ⟨fun h => h.trans ha.symm, fun h => h.trans ha⟩

variable {I : Type*}

def hit (n : I → ℕ) (a : I → ℤ) (x : ℕ) : Prop :=
  ∃ i, (x : ℤ) ≡ a i [ZMOD n i]

variable [Fintype I]

def period (n : I → ℕ) : ℕ := univ.lcm n

theorem period_ne {n : I → ℕ} (hn : ∀ i, 0 < n i) : period n ≠ 0 :=
  lcm_ne_zero_iff.mpr (fun i _ => (hn i).ne')

theorem divides_period (n : I → ℕ) (i : I) : n i ∣ period n :=
  dvd_lcm (mem_univ i)

/-- The density of the union for one choice of integer residues. -/
def density (n : I → ℕ) (a : I → ℤ) : ℝ :=
  (countBelow (hit n a) (period n) : ℝ) / period n

theorem density_is_limit {n : I → ℕ} (hn : ∀ i, 0 < n i) (a : I → ℤ) :
    HasDensity (hit n a) (density n a) := by
  apply hasDensity_periodic (Nat.pos_of_ne_zero (period_ne hn))
  intro x
  unfold hit
  apply exists_congr
  intro i
  have hd : (n i : ℤ) ∣ period n := by exact_mod_cast divides_period n i
  have he : ((period n + x : ℕ) : ℤ) ≡ x [ZMOD n i] := by
    rw [Nat.cast_add, Int.add_modEq_right_iff]
    exact hd
  exact ⟨fun h => he.symm.trans h, fun h => he.trans h⟩

def supports (n : I → ℕ) := fun i => support (period n) (n i)

def toWords (n : I → ℕ) (a : I → ℤ) := fun i => letters (period n) (a i)

theorem toWords_surjective {n : I → ℕ} (hn : ∀ i, 0 < n i) :
    Function.Surjective (toWords n) := by
  intro b
  choose a ha using fun i => letters_surjective (period_ne hn) (b i)
  exact ⟨a, funext ha⟩

theorem hit_iff_covered {n : I → ℕ} (hn : ∀ i, 0 < n i) (a : I → ℤ) (x : ℕ) :
    hit n a x ↔ encode (period n) x ∈ covered (supports n) (toWords n a) := by
  exact exists_congr (fun i =>
    modEq_iff_letters (period_ne hn) (divides_period n i) x (a i))

theorem count_eq_volume {n : I → ℕ} (hn : ∀ i, 0 < n i) (a : I → ℤ) :
    countBelow (hit n a) (period n) = (covered (supports n) (toWords n a)).ncard := by
  rw [countBelow_eq_fintype, ← Set.fintypeCard_eq_ncard]
  apply Fintype.card_congr
  exact Equiv.subtypeEquiv (encodeEquiv (period_ne hn))
    (fun x => hit_iff_covered hn a x.val)

/-- If every pair meeting in a also meets in b, then a covers at least
as much as b. This includes the equal-residue case. -/
theorem density_mono_of_pairs {n : I → ℕ} (hn : ∀ i, 0 < n i) (a b : I → ℤ)
    (h : ∀ i k, (∃ x : ℕ, (x : ℤ) ≡ a i [ZMOD n i] ∧ (x : ℤ) ≡ a k [ZMOD n k]) →
      ∃ y : ℕ, (y : ℤ) ≡ b i [ZMOD n i] ∧ (y : ℤ) ≡ b k [ZMOD n k]) :
    density n b ≤ density n a := by
  unfold density
  rw [count_eq_volume hn, count_eq_volume hn]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply union_mono_of_pairs
  rintro i k ⟨z, hzi, hzk⟩
  obtain ⟨x, rfl⟩ := (encodeEquiv (period_ne hn)).surjective z
  have he (l : I) := modEq_iff_letters (period_ne hn) (divides_period n l)
  obtain ⟨y, hyi, hyk⟩ := h i k ⟨x.val,
    (he i x.val (a i)).mpr hzi,
    (he k x.val (a k)).mpr hzk⟩
  exact ⟨encode (period n) y, (he i y (b i)).mp hyi,
    (he k y (b k)).mp hyk⟩

end Erdos278
