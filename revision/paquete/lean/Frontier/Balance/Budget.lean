import Frontier.Balance.Window

/-! The logarithm of the product that must be avoided grows by at
most d log(1/S) per step. The quadratic allowance is preserved. -/
namespace Frontier.Balance
open Finset
open scoped Classical
noncomputable section
open Reserve Real
variable {J : Type} [Fintype J] {C : Chart J} {R : ℕ → Prop} {k N : ℕ}
variable {X S T η a : ℝ} {r : J → ℝ}

def Paid (J : Type) [Fintype J] (S : ℝ) (N : ℕ) :=
  log N ≤ factor J*(log (1/S))^2

def Spent (J : Type) [Fintype J] (S : ℝ) (n N : ℕ) :=
  log N ≤ factor J*(log (1/S))^2 + n*log (1/S)

theorem log_four : 1 ≤ log 4 := by
  have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
  rw [log_div (by norm_num) (by norm_num),log_one] at hh
  rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
  linarith

theorem Spent.valid {n : ℕ} (h : Spent J S n N) (hn : n ≤ Fintype.card J)
    (hx : 4 ≤ 1/S) : log N ≤ 2*factor J*(log (1/S))^2 := by
  have hh := log_four.trans (log_le_log (by norm_num) hx)
  have he : (n:ℝ) ≤ factor J := (Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one)
  have hd : 0 ≤ factor J := by unfold factor; positivity
  apply h.trans
  linarith [mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ log (1/S)),
    mul_le_mul_of_nonneg_left (show log (1/S) ≤ log (1/S)^2 by nlinarith) hd]

theorem Spent.add {n q : ℕ} (h : Spent J S n N) (hn : 0 < N) (hq : 0 < q)
    (hh : (q:ℝ) ≤ 1/S) : Spent J S (n+1) (N*q) := by
  unfold Spent
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_succ]
  unfold Spent at h
  linarith [log_le_log (Nat.cast_pos.mpr hq) hh]

theorem Spent.next (h : Spent J S (Fintype.card J) N) (hs : 0 < S)
    (hx : 4 ≤ 1/S) (ht : Next C S T) : Paid J T N := by
  obtain ⟨hp,_,_,hu⟩ := ht.bounds hs
  have hh := log_four.trans (log_le_log (by norm_num) hx)
  have hy : 2*(1/S) ≤ 1/T := by
    rw [← mul_div_assoc,div_le_div_iff₀ hs hp]
    linarith
  have hg := log_le_log (by positivity) hy
  rw [log_mul (by norm_num) (by positivity)] at hg
  have hl := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
  rw [log_div (by norm_num) (by norm_num),log_one] at hl
  have he : (log (1/S))^2 + log (1/S) ≤ (log (1/T))^2 := by
    have hu : log (1/S)+1/2 ≤ log (1/T) := by linarith
    nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ log (1/S)+1/2) hu]
  apply h.trans
  have hd : 0 ≤ factor J := by unfold factor; positivity
  have hk := mul_le_mul_of_nonneg_left he hd
  unfold factor at hk ⊢
  linarith

end
end Frontier.Balance
