import Frontier.Balance.Frame

/-! A rival with no smaller product that matches or beats the actual
objective must be near, with a bound linear in the scale. -/
namespace Frontier.Balance
open Finset
open scoped Classical
noncomputable section
open Real
variable {J : Type} [Fintype J] {C : Chart J} {S : ℝ} {r z : J → ℝ}

theorem excess (z : ℝ) : 0 ≤ exp z - 1 - z := by linarith [add_one_le_exp z]

theorem quadratic {z : ℝ} (hz : 0 ≤ z) : z^2/4 ≤ exp z - 1 - z := by
  have he : exp z = exp (z/2) * exp (z/2) := by rw [← exp_add,add_halves]
  have hh := add_one_le_exp (z/2)
  nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ z/2 + 1) hh]

theorem Shape.cost (hr : Shape C S r) (hs : 0 < S) (hm : C.M*S ≤ 1) :
    ∑ i, (exp (r i)-1-r i) ≤ (C.M*S)^2 := by
  have hh : ∀ i, 0 ≤ r i := fun i => by linarith [hr.lower hs i]
  have hx (i : J) : exp (r i)-1-r i ≤ C.M*S*r i := by
    have hu : |r i| ≤ 1 := by rw [abs_of_nonneg (hh i)]; exact (hr.bound hs i).trans hm
    exact (le_abs_self _).trans ((abs_exp_sub_one_sub_id_le hu).trans
      (by rw [sq]; exact mul_le_mul_of_nonneg_right (hr.bound hs i) (hh i)))
  apply (sum_le_sum (s := univ) (fun i _ => hx i)).trans
  rw [← mul_sum,sq]
  exact mul_le_mul_of_nonneg_left (hr.cap hs) (mul_nonneg (by linarith [C.base]) hs.le)

theorem Shape.near (hr : Shape C S r) (hs : 0 < S) (hm : C.M*S ≤ 1)
    (hz : ∑ i, r i ≤ ∑ i, z i) (hw : ∑ i, exp (z i) ≤ ∑ i, exp (r i)) :
    Near C.K S z := by
  have he : ∑ i, (exp (z i)-1-z i) ≤ ∑ i, (exp (r i)-1-r i) := by
    simp only [sum_sub_distrib]
    linarith
  have hp : 0 ≤ C.M*S := mul_nonneg (by linarith [C.base]) hs.le
  have hi (i : J) : z i ≤ 2*(C.M*S) := by
    by_cases h : 0 ≤ z i
    · have hq := (quadratic h).trans ((single_le_sum (s := univ)
        (f := fun i => exp (z i)-1-z i) (fun i _ => excess _) (mem_univ i)).trans (he.trans (hr.cost hs hm)))
      nlinarith
    linarith
  have ha : 0 ≤ ∑ i, z i := le_trans (sum_nonneg fun i _ => by linarith [hr.lower hs i]) hz
  have hb (i : J) : 2*(C.M*S)-z i ≤ ∑ j, (2*(C.M*S)-z j) :=
    single_le_sum (f := fun j => 2*(C.M*S)-z j) (fun j _ => sub_nonneg.mpr (hi j)) (mem_univ i)
  intro i
  have hx := hb i
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ] at hx
  have hc := mul_le_mul_of_nonneg_right C.budget hs.le
  have hd := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card J)) hp
  rw [abs_le]
  constructor <;> linarith [hi i]

end
end Frontier.Balance
