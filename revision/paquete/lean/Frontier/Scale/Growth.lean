import Frontier.Scale.Private
import Frontier.Scale.Length

/-! A true binary-input exponential count, including bit costs of
the private primes used to distinguish different hole counts. -/
namespace Frontier.Scale
open Finset
open scoped Classical
noncomputable section
variable {k t m r : ℕ} {D : Finset ℕ}
open Anchor Abundant Orbit
variable {p : Rows D m → ℕ}
namespace Design
variable (h : Design r k D m p)
include h
theorem space : 2^(level k - 1) ≤ period D + 1 - m := by
  have hh : 4*k ≤ level k - 1 := by
    have hu := wide h.scale.start
    have hk := h.scale.start
    have ht : 5*k ≤ level k := by
      rw [mul_comm,level]
      exact Nat.mul_le_mul_left k (by omega)
    omega
  have he : m ≤ 2^(level k - 1) :=
    (((Nat.le_add_left _ _).trans_eq h.total).trans h.scale.capacity).trans
      (Nat.pow_le_pow_right (by decide) hh)
  have ht := h.level_large
  have hf : 2^(level k - 1) * 2 ≤ period D := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    exact h.base.lower_period
  omega

theorem many_values : 2^bits (moduli p) ≤ (values (moduli p) univ).card ^ 80 := by
  have hf := frame h.privatePart h.groups h.large.short h.margin
  have hc := Abundant.count h.privatePart h.groups.shape (Abundant.complete h.privatePart h.groups hf) h.large
  rw [long_size] at hc
  have hv := (Nat.pow_le_pow_left h.space m).trans ((Nat.pow_sub_le_descFactorial _ _).trans hc)
  refine le_trans ?_ (Nat.pow_le_pow_left hv 80)
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have ht := h.level_large
  calc
    bits (moduli p) ≤ 35 * level k * r := h.upper_length
    _ ≤ 35 * level k * (2*m) := Nat.mul_le_mul_left _ h.half
    _ = (70 * level k) * m := by ring
    _ ≤ (80 * (level k - 1)) * m := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

end Design
end
end Frontier.Scale
