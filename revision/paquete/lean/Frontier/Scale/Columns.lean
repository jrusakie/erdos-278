import Frontier.Scale.Interval
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Nat

/-! The shared period and the number of short rows. -/
namespace Frontier.Scale
open Finset
open scoped Classical
noncomputable section
variable {k t m r : ℕ} {D : Finset ℕ}
def period (D : Finset ℕ) := ∏ q ∈ D, q
def short (D : Finset ℕ) := ∑ q ∈ D, q

theorem Pool.cost (h : Pool k D) : short D ≤ budget k := by
  have he : (∑ q ∈ D, q) ≤ ∑ _q ∈ D, 16 * level k := sum_le_sum h.upper
  rwa [sum_const,smul_eq_mul,h.size,mul_comm (width k)] at he

theorem Pool.lower_period (h : Pool k D) : 2^level k ≤ period D := by
  have he : (∏ _q ∈ D, width k) ≤ ∏ q ∈ D, q :=
    prod_le_prod fun i hi => (h.lower i hi).le
  rw [prod_const,h.size] at he
  rw [level,pow_mul]
  exact he

theorem Pool.upper_period (h : Pool k D) (hk : 8 ≤ k) : period D ≤ 2^(2*level k) := by
  have he : (∏ q ∈ D, q) ≤ ∏ _q ∈ D, 2^(2*k) :=
    prod_le_prod fun i hi => (h.upper _ hi).trans (width_le hk)
  rw [prod_const,h.size,← pow_mul,Nat.mul_assoc 2 k] at he
  exact he

theorem Pool.positive (h : Pool k D) : 0 < period D := prod_pos fun i hi => (h.prime i hi).pos

theorem Pool.coprime (h : Pool k D) (hk : 8 ≤ k) {p : ℕ} (hp : Nat.Prime p)
    (ht : 2^(4*k) < p) : p.Coprime (period D) := by
  apply Nat.Coprime.prod_right
  intro q hq
  have he := (h.upper _ hq).trans ((width_le hk).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2*k ≤ 4*k)))
  exact Nat.coprime_of_lt_prime (h.prime _ hq).ne_zero (he.trans_lt ht) hp

theorem squarefree (hp : ∀ q ∈ D, Nat.Prime q) : Squarefree (period D) := by
  induction D using Finset.induction_on with
  | empty => simp [period]
  | @insert p D hd ih =>
    have h₁ := hp p (mem_insert_self _ _)
    have h₂ : ∀ q ∈ D, Nat.Prime q := fun q hq => hp _ (mem_insert_of_mem hq)
    have hc : p.Coprime (period D) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes h₁ (h₂ q hq)).mpr (fun he => hd (he.symm ▸ hq))
    rw [show period (insert p D) = p * period D from prod_insert hd]
    exact (Nat.squarefree_mul hc).mpr ⟨h₁.squarefree,ih h₂⟩

end
end Frontier.Scale
