import Frontier.Peel.Primorial
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-! Explicit powers and integer inequalities, including zero rows.
No asymptotic statement about primes is needed. -/
namespace Frontier.Peel

def digitsPerRow (r : ℕ) := Nat.log 2 r + 1
def order (r : ℕ) := Nat.log 2 (r * digitsPerRow r) / 4
def cutoff (r : ℕ) := 4 ^ order r
def capBits (r : ℕ) := 48 * r * cutoff r

theorem cutoff_pos (r : ℕ) : 0 < cutoff r := Nat.pow_pos (by decide : 0 < 4)

theorem within (r : ℕ) : digitsPerRow r ≤ 4 * (order r + 1) := by
  have hm := Nat.log_mono_right (b:=2)
    (Nat.le_mul_of_pos_right r (show 0 < digitsPerRow r from Nat.succ_pos _))
  unfold order
  unfold digitsPerRow at *
  omega

theorem scale (r : ℕ) : cutoff r ^ 2 = 2^(4*order r) := by
  rw [cutoff,← pow_mul,show 4 = (2:ℕ)^2 by decide,← pow_mul]
  congr 1
  ring

theorem bracket_upper (r : ℕ) : r * digitsPerRow r ≤ 16 * cutoff r ^ 2 := by
  rw [scale,show 16=(2:ℕ)^4 by decide,← pow_add]
  apply (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le.trans
  apply Nat.pow_le_pow_right (by decide)
  unfold order
  omega

theorem bracket_lower {r : ℕ} (hr : 0 < r) : cutoff r ^ 2 ≤ r * digitsPerRow r := by
  rw [scale]
  refine le_trans (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)) ?_
  exact Nat.pow_log_le_self _ (Nat.mul_pos hr (show 0 < digitsPerRow r from Nat.succ_pos _)).ne'

theorem square_bound (r : ℕ) : capBits r ^ 2 ≤ 2304 * (r^3 * digitsPerRow r) := by
  rcases Nat.eq_zero_or_pos r with h|h
  · simp [capBits,h]
  rw [capBits,mul_pow]
  exact (Nat.mul_le_mul_left ((48*r)^2) (bracket_lower h)).trans_eq (by ring)

theorem block_price (r : ℕ) :
    (cutoff r).primesLE.card * (2*r) * digitsPerRow r ≤ 32*r*cutoff r := by
  apply (Nat.mul_le_mul_left _ (within r)).trans
  calc
    _ = 8*r * ((order r+1) * (cutoff r).primesLE.card) := by ring
    _ ≤ 8*r * (4*cutoff r) := Nat.mul_le_mul_left _ (cutoff_count _)
    _ = 32*r*cutoff r := by ring

theorem letter_price (r : ℕ) :
    r*(r-1)/cutoff r * digitsPerRow r ≤ 16*r*cutoff r := by
  apply Nat.le_of_mul_le_mul_right _ (cutoff_pos r)
  calc
    _ = (r*(r-1)/cutoff r * cutoff r) * digitsPerRow r := by ring
    _ ≤ (r*r) * digitsPerRow r := Nat.mul_le_mul_right _
      ((Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le r 1)))
    _ = r * (r * digitsPerRow r) := by ring
    _ ≤ r * (16 * cutoff r^2) := Nat.mul_le_mul_left _ (bracket_upper r)
    _ = _ := by ring

end Frontier.Peel
