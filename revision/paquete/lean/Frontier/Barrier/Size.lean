import Frontier.Barrier.Space
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.GCongr

/-! Enough primes will occur in an interval short compared with the
square root of its starting point. Only a central binomial bound is used. -/
namespace Frontier.Barrier
open Finset

def primes (n : ℕ) := (range (2*n+1)).filter Nat.Prime

theorem many (n k : ℕ) (hn : 4 ≤ n) (hk : 2*n = 2^k) :
    n < k * (primes n).card := by
  have ha : 2^n < n.centralBinom := by
    have hh := Nat.four_pow_lt_mul_centralBinom n hn
    have he : 4^n = 2^n * 2^n := Nat.mul_pow 2 2 n
    by_contra! h
    exact hh.not_ge (he ▸ Nat.mul_le_mul (Nat.lt_two_pow_self (n := n)).le h)
  have hb : n.centralBinom ≤ (2*n)^(primes n).card := by
    let g (p : ℕ) := p ^ n.centralBinom.factorization p
    have he : ∏ p ∈ primes n, g p = n.centralBinom := by
      rw [primes,prod_filter,← Nat.prod_pow_factorization_centralBinom n]
      apply prod_congr rfl
      intro p _
      by_cases hp : p.Prime
      · exact ite_eq_left hp
      · rw [ite_eq_right hp,Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero]
    rw [← he,← prod_const]
    apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    intro p _
    unfold g
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.pow_factorization_choose_le (by omega)
  rw [hk,← Nat.pow_mul] at hb
  by_contra! h
  exact ha.not_ge (hb.trans (Nat.pow_le_pow_right (by decide) h))

def width (m : ℕ) := 2^(16*(m+1))
def slack (m : ℕ) := (m+1)^3
def gap (m : ℕ) := 16*slack m
def demand (m : ℕ) := 4^m * (2*gap m+1)
def bits (m : ℕ) := 64*(m+1)+1

theorem wide (m : ℕ) : 10*(m+1)^2 ≤ width m ∧ bits m * (3*demand m+2) ≤ width m := by
  have hm := Nat.lt_two_pow_self (n := m)
  have hm' : m+1 ≤ 2^m := hm
  have h₀ : 0 < 2^m := Nat.two_pow_pos _
  have h₁ : 0 < 4^m := Nat.pow_pos (by decide)
  constructor
  · calc
      _ ≤ 2^4 * (2^m)^2 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hm' _)
      _ ≤ width m := by
        rw [← Nat.pow_mul,← Nat.pow_add,width]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  · have hm₃ : slack m ≤ 2^(3*m) := by
      unfold slack
      rw [Nat.mul_comm 3, Nat.pow_mul]
      exact Nat.pow_le_pow_left hm' _
    have hp : 0 < 2^(3*m) := Nat.two_pow_pos _
    have hpos : 0 < 4^m * 2^(3*m) := Nat.mul_pos h₁ hp
    have hh : demand m ≤ 4^m * (33 * 2^(3*m)) := by
      apply Nat.mul_le_mul_left
      unfold gap
      omega
    calc
      _ ≤ (65*2^m) * (101 * (4^m * 2^(3*m))) := by
        apply Nat.mul_le_mul
        · unfold bits
          omega
        · rw [show 4^m * (33 * 2^(3*m)) = 33 * (4^m * 2^(3*m)) by ring] at hh
          omega
      _ = (65*101) * (2^(6*m)) := by
        rw [Nat.pow_mul 2 6, Nat.pow_mul 2 3,
          show 2^6 = 2*4*2^3 by decide, Nat.mul_pow, Nat.mul_pow]
        ring
      _ ≤ 2^16 * 2^(6*m) := Nat.mul_le_mul_right _ (by decide)
      _ ≤ width m := by
        rw [← Nat.pow_add,width]
        exact Nat.pow_le_pow_right (by decide) (by omega)

theorem slack_large (m : ℕ) : m+1 ≤ slack m := by
  unfold slack
  exact (pow_one (m+1)).symm.le.trans (Nat.pow_le_pow_right (Nat.succ_pos m) (by decide : 1 ≤ 3))

theorem lower_width (m : ℕ) : 10 ≤ width m := by
  exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos m))) (wide m).1

theorem supply (m : ℕ) :
    (2*(width m)^3+1) * demand m + 2*(width m)^2 < (primes ((width m)^4)).card := by
  let B := width m
  have hB : 10 ≤ B := lower_width m
  have hp : 4 ≤ B^4 := le_trans (by decide : 4 ≤ 10^4) (Nat.pow_le_pow_left hB _)
  have he : 2*B^4 = 2^(bits m) := by
    unfold B
    rw [bits,Nat.pow_succ 2 (64*(m+1)),width,← Nat.pow_mul,
      show 16*(m+1)*4 = 64*(m+1) by omega,Nat.mul_comm 2]
  have h := many _ _ hp he
  apply Nat.lt_of_mul_lt_mul_left (a := bits m)
  refine lt_of_le_of_lt ?_ h
  have h₂ : B^2 ≤ B^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₃ : 0 < B^3 := Nat.pow_pos (by omega)
  calc
    _ ≤ bits m * ((3*B^3) * demand m + 2*B^3) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ (show 2*B^3+1 ≤ 3*B^3 by omega))
        (Nat.mul_le_mul_left 2 h₂))
    _ = bits m * (3*demand m+2) * B^3 := by ring
    _ ≤ B * B^3 := Nat.mul_le_mul_right _ (wide m).2
    _ = B^4 := by ring

end Frontier.Barrier
