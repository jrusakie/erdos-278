import Frontier.Difference.Back
import Mathlib.Data.Nat.Log

/-! Separate the primes dividing the low divisor from all other primes.
For this operation there is no need to factor q. -/
namespace Frontier.Hybrid
variable {p q d k : ℕ}

def part (q p : ℕ) := q.gcd (p ^ Nat.log 2 q)
def outside (q d : ℕ) := q / part q d

theorem part_dvd (q p : ℕ) : part q p ∣ q := Nat.gcd_dvd_left _ _
theorem part_pos (hq : 0 < q) (p : ℕ) : 0 < part q p := Nat.gcd_pos_of_pos_left _ hq

theorem outside_mul (q d : ℕ) : part q d * outside q d = q :=
  Nat.mul_div_cancel' (part_dvd q d)

theorem outside_dvd (q d : ℕ) : outside q d ∣ q :=
  ⟨part q d,by rw [mul_comm,outside_mul]⟩

theorem captured (hq : 0 < q) (hp : p.Prime) (hd : p ∣ d) (hk : p^k ∣ q) :
    p^k ∣ part q d := by
  have hl : k ≤ Nat.log 2 q :=
    Nat.le_log_of_pow_le (by decide)
      ((Nat.pow_le_pow_left hp.two_le k).trans (Nat.le_of_dvd hq hk))
  exact Nat.dvd_gcd hk ((pow_dvd_pow _ hl).trans (pow_dvd_pow_of_dvd hd _))

theorem prime_part (hq : 0 < q) (hp : p.Prime) : part q p = p ^ q.factorization p := by
  apply Nat.dvd_antisymm
  · obtain ⟨k,_,he⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right q (p ^ Nat.log 2 q))
    change part q p = p^k at he
    rw [he]
    exact pow_dvd_pow _ ((hp.pow_dvd_iff_le_factorization hq.ne').mp (he ▸ part_dvd q p))
  · exact captured hq hp (dvd_refl _) ((hp.pow_dvd_iff_le_factorization hq.ne').mpr le_rfl)

theorem within (hq : 0 < q) (hp : p.Prime) (hd : p ∣ d) (h : p ∣ outside q d) : False := by
  have hu : p^(q.factorization p) ∣ part q d := captured hq hp hd ((hp.pow_dvd_iff_le_factorization hq.ne').mpr le_rfl)
  have hh : p^(q.factorization p+1) ∣ q := by
    rw [pow_succ]
    exact (Nat.mul_dvd_mul hu h).trans (dvd_of_eq (outside_mul q d))
  exact (Nat.not_succ_le_self _) ((hp.pow_dvd_iff_le_factorization hq.ne').mp hh)

theorem beyond (hp : p.Prime) (hd : ¬p ∣ d) (hk : p^k ∣ q) :
    p^k ∣ outside q d := by
  have hu : (p^k).Coprime (part q d) :=
    ((hp.coprime_iff_not_dvd.mpr hd).pow k (Nat.log 2 q)).of_dvd_right
      (Nat.gcd_dvd_right _ _)
  exact hu.dvd_of_dvd_mul_left (by rw [outside_mul]; exact hk)

end Frontier.Hybrid
