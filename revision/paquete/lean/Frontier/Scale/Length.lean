import Frontier.Scale.Bits

/-! The bit length has the same order as the exponent in the
meeting-graph bound, with explicit constants in both directions. -/
namespace Frontier.Scale
open Finset
open scoped Classical
noncomputable section
variable {k t m r : ℕ} {D : Finset ℕ}
theorem Bracket.logs (h : Bracket r k) : 2*k ≤ Nat.log 2 r ∧ Nat.log 2 r ≤ 4*k := by
  constructor
  · apply Nat.le_log_of_pow_le (by decide)
    have ht := h.start
    calc
      _ = width k * width k := by rw [Nat.mul_comm 2 k,pow_mul,sq]; rfl
      _ ≤ (16*k) * (width k * width k) := Nat.le_mul_of_pos_left _ (by omega)
      _ = budget k := by unfold budget level; ring
      _ ≤ r := by have := h.lower; omega
  have he := Nat.log_mono_right (b := 2) h.capacity
  rwa [Nat.log_pow (by decide)] at he

theorem Bracket.lower_exponent (h : Bracket r k) : r * Nat.log 2 r ≤ 1024 * (level k)^2 := by
  refine (Nat.mul_le_mul h.upper h.logs.2).trans_eq ?_
  unfold budget level
  ring

theorem Bracket.upper_exponent (h : Bracket r k) : 64 * (level k)^2 ≤ r * Nat.log 2 r := by
  refine le_trans ?_ (Nat.mul_le_mul h.lower h.logs.1)
  exact le_of_eq (by unfold budget level; ring)

theorem Design.length {p : Rows D m → ℕ} (h : Design r k D m p) :
    r^3 * Nat.log 2 r ≤ 16 * bits (moduli p)^2 ∧
    bits (moduli p)^2 ≤ 20 * (r^3 * Nat.log 2 r) := by
  constructor
  · calc
      _ = r^2 * (r * Nat.log 2 r) := by ring
      _ ≤ r^2 * (1024 * (level k)^2) := Nat.mul_le_mul_left _ h.scale.lower_exponent
      _ = 16 * (8 * level k * r)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.lower_length _)
  calc
    _ ≤ (35 * level k * r)^2 := Nat.pow_le_pow_left h.upper_length _
    _ = 1225 * ((level k)^2 * r^2) := by ring
    _ ≤ 1280 * ((level k)^2 * r^2) := Nat.mul_le_mul_right _ (by decide)
    _ = 20 * ((64 * (level k)^2) * r^2) := by ring
    _ ≤ 20 * ((r * Nat.log 2 r) * r^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h.scale.upper_exponent)
    _ = _ := by ring

end
end Frontier.Scale
