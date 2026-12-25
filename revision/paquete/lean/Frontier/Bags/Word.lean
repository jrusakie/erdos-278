import Frontier.Sieve.Terms
import Frontier.Orbit.Extension

/-! A word with zeros in positions which never distinguish two
rows for the first time has the same entire pattern. -/
namespace Frontier.Bags
open Finset Sieve
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c : I → ℕ} {S A B U V : Finset I}
variable {F K : Finset (Finset I)} {i j : I} {d r p q t h w : ℕ}
variable {x y k : ℕ}

def letter (p t x : ℕ) := x / p^t % p

def word (p : ℕ) (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => word p u k + p^k * u k

theorem word_lt (_hp : 0 < p) (u : ℕ → ℕ) (hu : ∀ t, u t < p) (k : ℕ) :
    word p u k < p^k := by
  induction k with
  | zero => simp [word]
  | succ k ih =>
    rw [word,add_comm,pow_succ]
    exact Peel.radix_lt (hu k) ih

theorem digit (hp : 0 < p) {u : ℕ → ℕ} (hu : ∀ t, u t < p) (ht : t < k) :
    letter p t (word p u k) = u t := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : t=k
    · subst t
      have hh := Nat.pow_pos hp (n:=k)
      rw [letter,word,Nat.add_mul_div_left _ _ hh,Nat.div_eq_of_lt (word_lt hp u hu k),
        zero_add,Nat.mod_eq_of_lt (hu _)]
    have hl : t < k := by omega
    have hh : word p u (k+1) ≡ word p u k [MOD p^k] := Nat.add_mul_mod_self_left _ _ _
    have hb : word p u (k+1) % (p^t*p) = word p u k % (p^t*p) :=
      hh.of_dvd (by rw [← pow_succ]; exact pow_dvd_pow _ hl)
    have hc := congrArg (· / p^t) hb
    rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self] at hc
    exact hc.trans (ih hl)

theorem successive (_hp : 0 < p) (x y k : ℕ) :
    x ≡ y [MOD p^(k+1)] ↔ x ≡ y [MOD p^k] ∧ letter p k x = letter p k y := by
  rw [pow_succ]
  constructor
  · intro he
    have hc := congrArg (· / p^k) (show x % (p^k*p) = y % (p^k*p) from he)
    rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self] at hc
    exact ⟨he.of_dvd (dvd_mul_right _ _),hc⟩
  rintro ⟨hl,hh⟩
  unfold letter at hh
  rw [Nat.ModEq,Peel.split_radix,Peel.split_radix,show x % p^k = y % p^k from hl,hh]

def first (p h x y : ℕ) :=
  let Z := (range h).filter fun t => ¬ x ≡ y [MOD p^(t+1)]
  if hz : Z.Nonempty then Z.min' hz else h

theorem first_le (p h x y : ℕ) : first p h x y ≤ h := by
  unfold first
  dsimp only
  split
  next hz => exact (mem_range.mp (mem_filter.mp (min'_mem _ hz)).1).le
  exact le_rfl

theorem detects (ht : t < h) (hl : x ≡ y [MOD p^t]) (he : ¬ x ≡ y [MOD p^(t+1)]) :
    first p h x y = t := by
  let Z := (range h).filter fun t => ¬ x ≡ y [MOD p^(t+1)]
  have hu : t ∈ Z := mem_filter.mpr ⟨mem_range.mpr ht,he⟩
  have hz : Z.Nonempty := ⟨t,hu⟩
  unfold first
  rw [dite_eq_left hz]
  apply le_antisymm (min'_le _ _ hu)
  exact le_of_not_gt (fun hm => (mem_filter.mp (min'_mem _ hz)).2
    (hl.of_dvd (pow_dvd_pow _ hm)))

end
end Frontier.Bags
