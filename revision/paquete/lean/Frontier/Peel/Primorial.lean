import Frontier.Arithmetic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.NumberTheory.Primorial

/-! A finite prime count bound. Splitting at the square root
suffices. The input to the optimizer need never be factored. -/
namespace Frontier.Peel
open Finset
open scoped Classical
noncomputable section

theorem trivial_count (n : ℕ) : n.primesLE.card ≤ n := by
  have hh : n.primesLE ⊂ range (n+1) := by
    refine ⟨filter_subset Nat.Prime _,?_⟩
    intro h
    exact Nat.not_prime_zero (Nat.mem_primesLE.mp (h (mem_range.mpr (Nat.succ_pos _)))).2
  have := card_lt_card hh
  rw [card_range] at this
  exact Nat.le_of_lt_succ this

theorem primes_above (k n : ℕ) :
    k * (n.primesLE \ Nat.primesLE (2^k)).card ≤ 2*n := by
  let V := n.primesLE \ Nat.primesLE (2^k)
  have he : 2^(k*V.card) ≤ 2^(2*n) := by
    calc
      _ = ∏ _ ∈ V, (2:ℕ)^k := by rw [prod_const,pow_mul]
      _ ≤ ∏ p ∈ V, p := by
        apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
        intro p hp
        obtain ⟨hm,hn⟩ := mem_sdiff.mp hp
        exact (lt_of_not_ge (fun hl =>
          hn (Nat.mem_primesLE.mpr ⟨hl,(Nat.mem_primesLE.mp hm).2⟩))).le
      _ ≤ ∏ p ∈ n.primesLE, p :=
        prod_le_prod_of_subset_of_one_le₀ sdiff_subset (fun _ _ => Nat.zero_le _)
          (fun _ h _ => (Nat.mem_primesLE.mp h).2.pos)
      _ = primorial n := (primorial_eq_prod_primesLE _).symm
      _ ≤ 4^n := primorial_le_four_pow _
      _ = 2^(2*n) := by rw [pow_mul]; rfl
  by_contra! h
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) h).not_ge he

theorem cutoff_count (k : ℕ) : (k+1) * (Nat.primesLE (4^k)).card ≤ 4*(4^k) := by
  have hs : (2:ℕ)^k ≤ 4^k := Nat.pow_le_pow_left (by decide) _
  have ha := card_sdiff_add_card_eq_card (Nat.primesLE_mono hs)
  have hb : k*(Nat.primesLE (2^k)).card ≤ 4^k :=
    (Nat.mul_le_mul (Nat.lt_two_pow_self (n:=k)).le (trivial_count _)).trans_eq
      (Nat.mul_pow 2 2 k).symm
  have hc := primes_above k (4^k)
  have hd := congrArg (k * ·) ha
  have he := trivial_count (4^k)
  rw [Nat.mul_add] at hd
  rw [Nat.succ_mul]
  omega

end
end Frontier.Peel
