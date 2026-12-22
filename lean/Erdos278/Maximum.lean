import Erdos278.Spectrum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Floor

/-!
# Extracting the greatest covered volume

Both the expression for the base and the argument of the integer logarithm
use only supports and alphabet sizes. The base is greater than the sum of
all coefficients, so there is no carry between consecutive exponents.
-/

noncomputable section
open scoped Classical
open Finset
namespace Erdos278

theorem leading_place {A : Type*} [Fintype A] [Nonempty A] (f : A → ℕ)
    (b : ℕ) (hb : Fintype.card A < b) :
    IsGreatest (Set.range f) (Nat.log b (∑ a, b ^ f a)) := by
  obtain ⟨x, hx, hmax⟩ := exists_max_image univ f univ_nonempty
  have hb' : 0 < b := lt_of_le_of_lt (Nat.zero_le _) hb
  have hl : b ^ f x ≤ ∑ a, b ^ f a :=
    single_le_sum (f := fun a => b ^ f a) (fun _ _ => Nat.zero_le _) hx
  have hu : (∑ a, b ^ f a) < b ^ (f x + 1) := by
    calc
      (∑ a, b ^ f a) ≤ univ.card (α := A) • b ^ f x :=
        sum_le_card_nsmul _ _ _ (fun a ha => Nat.pow_le_pow_right hb' (hmax a ha))
      _ = Fintype.card A * b ^ f x := by rw [card_univ, smul_eq_mul]
      _ < b * b ^ f x := Nat.mul_lt_mul_of_pos_right hb (pow_pos hb' _)
      _ = b ^ (f x + 1) := (pow_succ' _ _).symm
  rw [Nat.log_eq_of_pow_le_of_lt_pow hl hu]
  refine ⟨⟨x, rfl⟩, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact hmax a (mem_univ _)

variable {I J : Type*} {D : J → Type*} [Fintype I] [Fintype J]
local notation "Ω" => Word D

def radix (I : Type*) [Fintype I] (d : J → ℕ) : ℕ :=
  (∏ j, d j) ^ Fintype.card I + 1

/-- This is a formula. It has no maximization, feasibility predicate,
or quantification over the words that define the cylinders. -/
def maximumFormula (S : I → Finset J) (d : J → ℕ) : ℕ :=
  Nat.log (radix I d) ⌊spectrum S d (radix I d : ℚ)⌋₊

theorem maximum_exact [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)] (S : I → Finset J) :
    IsGreatest (Set.range (fun a : I → Ω => (covered S a).ncard))
      (maximumFormula S (fun j => Fintype.card (D j))) := by
  let d := fun j => Fintype.card (D j)
  let b := radix I d
  have hb : Fintype.card (I → Ω) < b := by
    unfold b radix d Word
    rw [Fintype.card_fun, Fintype.card_pi]
    exact Nat.lt_succ_self _
  have hn : (b : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hb))
  unfold maximumFormula
  rw [spectrum_eq_sum (D := D) S hn]
  have hc : (∑ a : I → Ω, (b : ℚ) ^ (covered S a).ncard) =
      ((∑ a : I → Ω, b ^ (covered S a).ncard : ℕ) : ℚ) := by
    rw [Nat.cast_sum]
    simp only [Nat.cast_pow]
  rw [hc, Nat.floor_natCast]
  exact leading_place (fun a : I → Ω => (covered S a).ncard) b hb

end Erdos278
