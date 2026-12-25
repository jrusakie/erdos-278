import Frontier.Bags.Generate

/-! Even counting repeated states, each bag list is at most linear
in the row count with a constant depending on the width alone. -/
namespace Frontier.Bags
open Finset Sieve
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c : I → ℕ} {S A B U V : Finset I}
variable {F K : Finset (Finset I)} {i j : I} {d r p q t h w : ℕ}
variable {m : ℕ}

def dim (w : ℕ) := (w+1)*(w+1)*(2*w)

def base (w : ℕ) := (4*w+1)*(2*w+1)^(w+1)

def factor (w : ℕ) := (base w)^(dim w) * (2*dim w+1)^(2*dim w) * 2

theorem absorb (d k : ℕ) : k^d ≤ (d+1)^d * 2^k := by
  let m := k/(d+1)
  have he := (Nat.lt_mul_div_succ k (Nat.succ_pos d)).le
  have hh : k ≤ (d+1) * 2^m :=
    he.trans (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=m)))
  have ht : m*d ≤ k :=
    (Nat.mul_le_mul_left m (Nat.le_succ d)).trans (Nat.div_mul_le_self k (d+1))
  refine (Nat.pow_le_pow_left hh d).trans ?_
  rw [mul_pow,← pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ht)

theorem power (r : ℕ) : 2^bits r ≤ 2*(r+1) := by
  rcases Nat.eq_zero_or_pos r with h|h
  · subst r; decide
  rw [bits,pow_succ']
  exact Nat.mul_le_mul_left _ ((Nat.pow_log_le_self _ h.ne').trans (Nat.le_succ r))

theorem input_bound (r w : ℕ) (hm : m ≤ w+1) :
    (depthBound r w + 1)*(2*w+1)^m ≤ base w * (bits r)^2 := by
  have hh : 1 ≤ (bits r)^2 := Nat.one_le_pow _ _ (by unfold bits; omega)
  calc
    _ ≤ ((4*w+1)*(bits r)^2)*(2*w+1)^(w+1) := by
        apply Nat.mul_le_mul _ (Nat.pow_le_pow_right (by omega) hm)
        rw [depthBound,add_mul,one_mul]
        exact Nat.add_le_add_left hh _
    _ = _ := by unfold base; ring

theorem linear (r w : ℕ) (hm : m ≤ w+1) :
    places m (2*w) (depthBound r w) ≤ factor w * (r+1) := by
  have hh : m*m*(2*w).primesLE.card ≤ dim w :=
    Nat.mul_le_mul (Nat.mul_le_mul hm hm) (Peel.trivial_count _)
  have hp : 0 < (depthBound r w+1)*(2*w+1)^m := Nat.mul_pos
    (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _))
  calc
    _ ≤ (base w * (bits r)^2)^dim w :=
      (Nat.pow_le_pow_right hp hh).trans (Nat.pow_le_pow_left (input_bound r w hm) _)
    _ = (base w)^dim w * (bits r)^(2*dim w) := by rw [mul_pow,← pow_mul]
    _ ≤ (base w)^dim w * ((2*dim w+1)^(2*dim w)*(2*(r+1))) :=
      Nat.mul_le_mul_left _ ((absorb _ _).trans (Nat.mul_le_mul_left _ (power r)))
    _ = _ := by unfold factor; ring

end
end Frontier.Bags
