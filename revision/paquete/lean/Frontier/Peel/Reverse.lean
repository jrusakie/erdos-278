import Frontier.Arithmetic

/-! Reversing the low base-p digits turns prefixes into aligned
integer intervals. Decoding an endpoint is arithmetic. -/
namespace Frontier.Peel

def rev (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => p * rev p k x + (x / p^k) % p

def read (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, z => read p k (z / p) + p^k * (z % p)

variable {p k x y t : ℕ}

theorem radix_lt {q a b n : ℕ} (ha : a < n) (hb : b < q) :
    q*a+b < q*n := by
  have hh := Nat.mul_le_mul_left q (show a+1 ≤ n from ha)
  rw [Nat.mul_succ] at hh
  omega

theorem digits (hp : 0 < p) (k x : ℕ) : rev p k x < p^k := by
  induction k with
  | zero => simp [rev]
  | succ k ih =>
    rw [rev,pow_succ']
    exact radix_lt ih (Nat.mod_lt _ hp)

theorem split_radix (p k x : ℕ) :
    x % (p^k * p) = x % p^k + p^k * ((x/p^k)%p) := by
  have hh := Nat.mod_add_div (x % (p^k * p)) (p^k)
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at hh
  exact hh.symm

theorem same_prefix (hp : 0 < p) (k x y : ℕ) :
    rev p k x = rev p k y ↔ x ≡ y [MOD p^k] := by
  induction k with
  | zero => simp [rev,Nat.ModEq,Nat.mod_one]
  | succ k ih =>
    rw [rev,rev,pow_succ]
    constructor
    · intro he
      have hh := congrArg (· / p) he
      rw [Nat.mul_add_div hp,Nat.mul_add_div hp,
        Nat.div_eq_of_lt (Nat.mod_lt _ hp),Nat.div_eq_of_lt (Nat.mod_lt _ hp),
        Nat.add_zero,Nat.add_zero] at hh
      rw [hh] at he
      have hg := Nat.add_left_cancel he
      change x % (p^k*p) = y % (p^k*p)
      rw [split_radix,split_radix,show x % p^k = y % p^k from ih.mp hh,hg]
    · intro h
      rw [ih.mpr (h.of_dvd (dvd_mul_right _ _))]
      have he := congrArg (· / p^k) (show x % (p^k*p) = y % (p^k*p) from h)
      rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self] at he
      exact congrArg (p * rev p k y + ·) he

theorem project_prefix (hp : 0 < p) (h : k ≤ t) (x : ℕ) :
    rev p t x / p^(t-k) = rev p k x := by
  induction t, h using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    rw [show t+1-k = t-k+1 by omega,pow_succ',← Nat.div_div_eq_div_mul,rev,
      Nat.mul_add_div hp,Nat.div_eq_of_lt (Nat.mod_lt _ hp),Nat.add_zero,ih]

theorem decode (hp : 0 < p) (hz : x < p^k) :
    read p k x < p^k ∧ rev p k (read p k x) = x := by
  induction k generalizing x with
  | zero => simp only [pow_zero] at hz; simp [read,rev,show x=0 by omega]
  | succ k ih =>
    have hh : 0 < p^k := Nat.pow_pos hp
    have hu : x/p < p^k := by rw [Nat.div_lt_iff_lt_mul hp,← pow_succ]; exact hz
    obtain ⟨hl,he⟩ := ih hu
    rw [read,rev]
    constructor
    · rw [Nat.add_comm,pow_succ]
      exact radix_lt (Nat.mod_lt _ hp) hl
    have hd : read p k (x/p) + p^k * (x%p) ≡ read p k (x/p) [MOD p^k] := by
      exact Nat.add_mul_mod_self_left _ _ _
    rw [(same_prefix hp _ _ _).mpr hd,he,Nat.add_mul_div_left _ _ hh,
      Nat.div_eq_of_lt hl,zero_add,Nat.mod_mod,Nat.div_add_mod]

end Frontier.Peel
