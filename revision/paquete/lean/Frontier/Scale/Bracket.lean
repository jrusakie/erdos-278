import Frontier.Scale.Primes
import Mathlib.Data.Nat.Find

/-! Integer parameters for every sufficiently large input size. -/
namespace Frontier.Scale
open Finset
open scoped Classical
noncomputable section
variable {k t m r : ℕ} {D : Finset ℕ}
structure Bracket (r k : ℕ) : Prop where
  start : 8 ≤ k
  lower : 2 * budget k ≤ r
  upper : r ≤ 16 * budget k

theorem k_le (k : ℕ) : k ≤ level k := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k)

theorem index_le (k : ℕ) : k ≤ budget k := by
  have hh := Nat.le_mul_of_pos_right (16*level k) (show 0 < width k from Nat.two_pow_pos _)
  have := k_le k
  unfold budget
  omega

theorem step (hk : 8 ≤ k) : budget (k+1) ≤ 8 * budget k := by
  have hs : k+1 ≤ 2*k := by omega
  unfold budget level width
  rw [pow_succ]
  calc
    _ ≤ 16 * (2*k * (2^k * 2)) * (2^k * 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hs))
    _ = _ := by ring

theorem bracket (hr : 16777216 ≤ r) : ∃ k, Bracket r k := by
  let P (k : ℕ) := 2 * budget k ≤ r
  have h₀ : P 8 := hr
  let k := Nat.findGreatest P (r+1)
  have h₁ : 8 ≤ k := Nat.le_findGreatest (by omega) h₀
  have h₂ : 2 * budget k ≤ r := Nat.findGreatest_spec (P := P) (by omega : 8 ≤ r+1) h₀
  have hk : k ≤ r := (index_le k).trans (by omega)
  have hl : ¬ 2 * budget (k+1) ≤ r :=
    Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self k) (Nat.succ_le_succ hk)
  have := step h₁
  exact ⟨k,h₁,h₂,by omega⟩

theorem Bracket.capacity (h : Bracket r k) : r ≤ 2^(4*k) := by
  have h₁ : 256 ≤ width k := Nat.pow_le_pow_right (by decide : 0 < 2) h.start
  have h₂ : k ≤ width k := (Nat.lt_two_pow_self (n := k)).le
  calc
    r ≤ 16 * budget k := h.upper
    _ = (256*k) * width k ^ 2 := by unfold budget level; ring
    _ ≤ (width k * width k) * width k ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul h₁ h₂)
    _ = 2^(4*k) := by rw [Nat.mul_comm 4 k,pow_mul]; unfold width; ring

end
end Frontier.Scale
