import Frontier.Range.Length
import Frontier.Range.Retain

/-! A finite additive error in the exponent, and an alternative
explicit uniform ratio for arbitrarily small losses. -/
namespace Frontier.Range
open Finset Scale
open scoped Classical
noncomputable section
variable {k m r : ℕ} {D : Finset ℕ}
variable {p g : Rows D m → ℕ}
open Abundant

namespace Refit
variable (h : Refit r k D m p)
include h

theorem lengths : r^3 * Nat.log 2 r ≤ 1024 * bits (moduli p)^2 ∧
    bits (moduli p)^2 ≤ r^3 * Nat.log 2 r := by
  constructor
  · calc
      _ = r^2 * (r * Nat.log 2 r) := by ring
      _ ≤ r^2 * (1024 * (level k)^2) := Nat.mul_le_mul_left _ h.scale.lower_exponent
      _ = 1024 * (level k * r)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.lower_length _)
  calc
    _ ≤ (5 * level k * r)^2 := Nat.pow_le_pow_left h.upper_length _
    _ = 25 * ((level k)^2 * r^2) := by ring
    _ ≤ 64 * ((level k)^2 * r^2) := Nat.mul_le_mul_right _ (by decide)
    _ = 64 * (level k)^2 * r^2 := by ring
    _ ≤ (r * Nat.log 2 r) * r^2 := Nat.mul_le_mul_right _ h.scale.upper_exponent
    _ = _ := by ring

theorem close (hv : 2^((ell D-2)*m) ≤ (Abundant.densities (moduli p)).card) :
    2^bits (moduli p) ≤ (Abundant.densities (moduli p)).card^2 * 2^(9*r*Nat.log 2 r) := by
  have he : 17*k*r ≤ 9*r*Nat.log 2 r := by
    have := h.scale.logs.1
    rw [mul_right_comm 9]
    exact Nat.mul_le_mul_right _ (by omega)
  refine (Nat.pow_le_pow_right (by decide : 0 < 2)
    (h.split_length.trans (Nat.add_le_add_left he _))).trans ?_
  rw [pow_add,mul_comm 2, pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hv 2)

theorem ratio (hv : 2^((ell D-2)*m) ≤ (Abundant.densities (moduli p)).card)
    (t : ℕ) (ht : (34*t+2)^4 ≤ r) :
    (2^bits (moduli p))^t ≤ (Abundant.densities (moduli p)).card^(2*t+1) := by
  have hw : 34*t+2 ≤ width k := by
    have hb := ht.trans h.scale.capacity
    rw [mul_comm 4 k,pow_mul] at hb
    exact Nat.le_of_not_gt (fun hm => (Nat.pow_lt_pow_left hm (by decide : 4 ≠ 0)).not_ge hb)
  have hk := h.scale.start
  have hl := (limits_ell hk h.base).1
  have he : 17*k*r*t ≤ (ell D-2)*m := by
    calc
      _ ≤ 17*k*(2*m)*t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h.half)
      _ = (34*t*k)*m := by ring
      _ ≤ _ := by
        have hh := Nat.mul_le_mul_right k hw
        rw [add_mul,mul_comm (width k)] at hh
        unfold level at hl
        exact Nat.mul_le_mul_right _ (by omega)
  refine le_trans ?_ (Nat.pow_le_pow_left hv _)
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ (2*((ell D-2)*m) + 17*k*r)*t := Nat.mul_le_mul_right _ h.split_length
    _ = (ell D-2)*m*(2*t) + 17*k*r*t := by ring
    _ ≤ (ell D-2)*m*(2*t) + (ell D-2)*m := Nat.add_le_add_left he _
    _ = _ := by ring

end Refit
end
end Frontier.Range
