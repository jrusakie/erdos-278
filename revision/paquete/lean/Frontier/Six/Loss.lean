import Frontier.Six.Overlap
import Mathlib.Tactic.Linarith

/-! Any actual meeting gives an upper bound. Equality means exactly
one unordered pair meets. -/
namespace Frontier.Six
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {m : ℕ} {n a b x y : I → ℕ}
variable {S T U V : Finset I} {i j u v : I} {B : Finset (Finset I)} {C : List (I → ℕ)}
open Compact Peel

def cap (n : I → ℕ) (D : ℕ) := (∑ u, 1 / (n u : ℝ)) - 1 / (D : ℝ)

theorem part {L d : ℕ} (hL : 0 < L) (hd : 0 < d) (he : d ∣ L) :
    ((L / d : ℕ) : ℝ) / L = 1 / (d : ℝ) := by
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hL.ne') (Nat.cast_ne_zero.mpr hd.ne'),one_mul]
  exact_mod_cast Nat.div_mul_cancel he

theorem meeting (hn : ∀ i, 0 < n i) (he : i ≠ j) (hm : Meets n a i j) :
    fraction n a univ ≤ cap n (pair n i j) ∧
    (fraction n a univ = cap n (pair n i j) ↔ Only n a i j) := by
  have hp : 0 < period n := span_pos hn _
  have hp' : (0:ℝ) < period n := Nat.cast_pos.mpr hp
  have h₁ : 1 / (pair n i j : ℝ) = ((period n / pair n i j : ℕ) : ℝ) / period n :=
    (part hp (Nat.lcm_pos (hn _) (hn _)) (divisor n i j)).symm
  have h₂ : (∑ u, 1 / (n u : ℝ)) = ((∑ u, period n / n u : ℕ) : ℝ) / period n := by
    rw [Nat.cast_sum,div_eq_mul_inv,Finset.sum_mul]
    apply sum_congr rfl
    intro u _
    rw [← div_eq_mul_inv]
    exact (part hp (hn u) (dvd_lcm (mem_univ u))).symm
  change ((area n univ a).card : ℝ) / period n ≤ _ ∧
    (((area n univ a).card : ℝ) / period n = _ ↔ _)
  rw [cap,h₁,h₂,le_sub_iff_add_le,eq_sub_iff_add_eq,← add_div,
    div_le_div_iff_of_pos_right hp',div_left_inj' hp'.ne',← Nat.cast_add,Nat.cast_le,
    Nat.cast_inj]
  exact cost hn he hm

theorem cap_le {d D : ℕ} (hd : 0 < d) (h : d ≤ D) (n : I → ℕ) :
    cap n d ≤ cap n D := by
  exact sub_le_sub_left (one_div_le_one_div_of_le (Nat.cast_pos.mpr hd) (Nat.cast_le.mpr h)) _

theorem cap_lt {d D : ℕ} (hd : 0 < d) (h : d < D) (n : I → ℕ) :
    cap n d < cap n D := by
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt (Nat.cast_pos.mpr hd) (Nat.cast_lt.mpr h)) _

end
end Frontier.Six
