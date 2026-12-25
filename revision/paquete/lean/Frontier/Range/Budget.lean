import Frontier.Scale.Separation

/-! Working bit lengths. The common period is d. Long private
primes will need only log₂ d + O(log r) bits. -/
namespace Frontier.Range
open Finset Scale
open scoped Classical
noncomputable section
variable {k r : ℕ} {D : Finset ℕ}

def ell (D : Finset ℕ) := Nat.log 2 (Scale.period D)

theorem long_level (hk : 8 ≤ k) : 32*k+4 ≤ level k := by
  have hh := wide hk
  have he : 36*k ≤ level k := by
    rw [mul_comm 36,level]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

theorem limits_ell (hk : 8 ≤ k) (h : Pool k D) : level k ≤ ell D ∧ ell D ≤ 2*level k := by
  refine ⟨Nat.le_log_of_pow_le (by decide) h.lower_period,?_⟩
  have hh := Nat.log_mono_right (b := 2) (h.upper_period hk)
  rwa [Nat.log_pow (by decide)] at hh

theorem price (hk : 8 ≤ k) (h : Pool k D) : ell D + 16*k ≤ 2^(2*k) := by
  have := (limits_ell hk h).2
  have := long_level hk
  exact le_trans (by omega) (Scale.width_le hk)

theorem batches (h : Bracket r k) (d : ℕ) : 2 * (d * (8*k*r)) ≤ d * 2^(8*k) := by
  have hk := h.start
  have ha : 2*(8*k) ≤ 2^k := by rw [← mul_assoc]; exact wide hk
  calc
    _ = d * (2*(8*k)*r) := by ring
    _ ≤ d * (2^k * 2^(4*k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ha h.capacity)
    _ ≤ _ := by
      rw [← pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem seats (h : Bracket r k) (d : ℕ) :
    d+d*2^(8*k)*r ≤ 2*d*2^(12*k) := by
  have hh := Nat.mul_le_mul_left (d*2^(8*k)) h.capacity
  rw [mul_assoc d _ (2^(4*k)),← pow_add,show 8*k+4*k=12*k by omega] at hh
  have := Nat.le_mul_of_pos_right d (Nat.two_pow_pos (12*k))
  rw [mul_assoc 2 d]
  omega

theorem cost (h : Bracket r k) (hD : Pool k D) :
    (ell D + 16*k) * (Scale.period D + Scale.period D*2^(8*k)*r) ≤
      2^(ell D + 16*k - 1) := by
  have hd : Scale.period D ≤ 2^(ell D + 1) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have hk := h.start
  refine (Nat.mul_le_mul (price hk hD) (seats h _)).trans ?_
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hd))).trans ?_
  rw [← pow_succ',← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end
end Frontier.Range
