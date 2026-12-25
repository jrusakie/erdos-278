import Frontier.Peel.Bounds
import Frontier.Peel.Candidates

/-! Uniform bound as a function solely of the row count. The
combinatorial size of the list is proved, including multiplicity. -/
namespace Frontier.Peel
open Finset
open scoped Classical
noncomputable section

theorem payment_bound (r : ℕ) :
    exponent (cutoff r) r * digitsPerRow r ≤ capBits r := by
  rw [exponent,Nat.add_mul,capBits]
  apply (Nat.add_le_add (letter_price r) (block_price r)).trans_eq
  ring

theorem compressed (r : ℕ) :
    (r+1)^exponent (cutoff r) r ≤ 2^capBits r := by
  have hh : r+1 ≤ 2^digitsPerRow r := Nat.lt_pow_succ_log_self (by decide) _
  apply (Nat.pow_le_pow_left hh _).trans
  rw [← pow_mul,Nat.mul_comm]
  exact Nat.pow_le_pow_right (by decide) (payment_bound r)

variable {I : Type*} [Fintype I] {n : I → ℕ}

def trials (n : I → ℕ) := candidates (cutoff (Fintype.card I)) n

theorem trials_bound (n : I → ℕ) :
    (trials n).length ≤ 2^capBits (Fintype.card I) :=
  (candidates_size (cutoff_pos _) n).trans (compressed _)

theorem trials_cover (hn : ∀ i, 0 < n i) (a : I → ℕ) :
    ∃ b ∈ trials n, Compact.Nested n univ b a :=
  dominate _ hn _

theorem uniform (hn : ∀ i, 0 < n i) :
    let r := Fintype.card I
    let B := capBits r
    B^2 ≤ 2304 * (r^3 * (Nat.log 2 r+1)) ∧ (trials n).length ≤ 2^B ∧
    ∀ a : I → ℕ, ∃ b ∈ trials n, Compact.Nested n univ b a :=
  ⟨square_bound _,trials_bound _,trials_cover hn⟩

end
end Frontier.Peel
