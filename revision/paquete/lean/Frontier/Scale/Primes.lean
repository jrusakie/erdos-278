import Frontier.Barrier.Size
import Mathlib.Data.Nat.Log

/-! A supply of distinct primes at a controlled bit length from
the elementary central binomial coefficient bound. -/
namespace Frontier.Scale
open Finset
open scoped Classical
noncomputable section
variable {k t m r : ℕ} {D : Finset ℕ}
def width (k : ℕ) := 2^k
def level (k : ℕ) := k * width k
def budget (k : ℕ) := 16 * level k * width k

theorem wide (hk : 8 ≤ k) : 16*k ≤ width k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [width,pow_succ]
    unfold width at ih
    omega

theorem width_le (hk : 8 ≤ k) : 16 * level k ≤ 2^(2*k) := by
  rw [level,← Nat.mul_assoc,Nat.mul_comm 2 k,pow_mul,sq]
  exact Nat.mul_le_mul_right _ (wide hk)

theorem enough (hk : 8 ≤ k) : ∃ n, 2*n ≤ 16 * level k ∧ 2 * width k < (Barrier.primes n).card := by
  let e := Nat.log 2 (4 * level k) + 1
  let n := 2^e
  have ht := Nat.two_pow_pos k
  have hp : 4 ≤ 4 * level k := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) ht)
  have hn : 4 * level k < n := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have hu : 2*n ≤ 16 * level k := by
    have hh := Nat.pow_log_le_self 2 (show 4 * level k ≠ 0 by omega)
    rw [show n = 2^(Nat.log 2 (4 * level k)) * 2 from pow_succ _ _]
    omega
  have he : 2*n = 2^(e+1) := by rw [pow_succ,mul_comm]
  have hs : e+1 ≤ 2*k := by
    have hm := Nat.log_mono_right (b:=2) (hu.trans (width_le hk))
    rwa [he,Nat.log_pow (by decide),Nat.log_pow (by decide)] at hm
  have hm := Barrier.many n (e+1) (by omega) he
  refine ⟨n,hu,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a := 2*k)
  calc
    _ = 4 * level k := by unfold level; ring
    _ < n := hn
    _ < _ := hm.trans_le (Nat.mul_le_mul_right _ hs)

end
end Frontier.Scale
