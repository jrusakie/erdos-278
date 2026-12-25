import Frontier.Packing.Primes
import Frontier.Packing.Mark

/-! Running cost and gain. All estimates are finite. -/
namespace Frontier.Packing
open Finset
open scoped Classical
noncomputable section
def density (q : ℕ) (s : Finset ℕ) (a : Vector) := (holes q s a : ℝ) / q

theorem gain {U V W H q p : ℕ} (hq : 0 < q) (hp : 0 < p) (e : V + W = p * U)
    (h : U ≤ H * W) {R : ℝ} (hR : 0 ≤ R) :
    (V:ℝ) / ↑(q*p) * (H + (1/(p:ℝ) + R)) ≤ (U:ℝ) / q * (H + R) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have he : (V:ℝ) + W = p * (U:ℝ) := by exact_mod_cast e
  have ha : (U:ℝ) ≤ H * (W:ℝ) := by exact_mod_cast h
  have hh : (V:ℝ)/p ≤ U := (div_le_iff₀ hp').mpr (by nlinarith)
  rw [Nat.cast_mul]
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hq']
  rw [← mul_assoc, mul_right_comm _ (q:ℝ) (p:ℝ)]
  simp only [div_eq_mul_inv] at hh ⊢
  -- Clear the one remaining small denominator by comparison.
  exact mul_le_mul_of_nonneg_right
    (by nlinarith only [hh,ha,congrArg (· * ((H:ℝ)+R)) he,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) W) hR]) hq'.le

theorem update {S ε R η x : ℝ} (he : 0 < ε) (hl : ε < 1) (hu : 2*ε ≤ η)
    (hs : 0 < S) (ht : S ≤ ε*ε) (h : η + (1-ε)*R ≤ 1) (hb : x*(η+S) ≤ η*η) :
    R + S ≤ 1 ∧ x + (1-ε)*(R+S) ≤ 1 := by
  have ha : (1-ε)*S ≤ ε*ε := by nlinarith
  have hd : (1-ε)*S ≤ ε*η := by nlinarith
  have hx : x ≤ η-(1-ε)*S := by
    apply le_of_mul_le_mul_right _ (show 0 < η+S by linarith)
    nlinarith only [hb,mul_le_mul_of_nonneg_right hd hs.le]
  constructor
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr hl)
    nlinarith
  · linarith

end
end Frontier.Packing
