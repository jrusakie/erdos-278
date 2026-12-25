import Frontier.Barrier.Target
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! All logarithmic comparisons here are exact inequalities, never
floating point evaluations. The construction itself is over naturals. -/
namespace Frontier.Barrier
open Real
noncomputable section

def step (R p : ℕ) := (R:ℝ)^2 * log ((p:ℝ)/(p-1:ℝ))

theorem approx (R p x : ℕ) (E : ℝ) (hp : 1 < p)
    (hl : (x:ℝ) * p ≤ (R:ℝ)^2 + E*p)
    (hu : (R:ℝ)^2 ≤ ((x:ℝ)+E) * (p-1:ℝ)) :
    |step R p - x| ≤ E := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  have hv : (0:ℝ) < p := by linarith
  have ht : (0:ℝ) < p-1 := by linarith
  have h := div_pos hv ht
  have h₁ := Real.one_sub_inv_le_log_of_pos h
  have h₂ := Real.log_le_sub_one_of_pos h
  rw [show 1-((p:ℝ)/(p-1:ℝ))⁻¹ = 1/(p:ℝ) by field_simp; ring] at h₁
  rw [show (p:ℝ)/(p-1:ℝ)-1 = 1/(p-1:ℝ) by field_simp; ring] at h₂
  rw [abs_le,step]
  have hw := sq_nonneg (R:ℝ)
  constructor
  · have hb : (x:ℝ) - E ≤ (R:ℝ)^2 * (1/(p:ℝ)) := by
      rw [← mul_div_assoc,mul_one, le_div_iff₀ hv]
      linarith
    linarith [hb.trans (mul_le_mul_of_nonneg_left h₁ hw)]
  · have hb : (R:ℝ)^2 * (1/(p-1:ℝ)) ≤ (x:ℝ)+E := by
      rw [← mul_div_assoc,mul_one, div_le_iff₀ ht]
      exact hu
    linarith [(mul_le_mul_of_nonneg_left h₂ hw).trans hb]

variable {m R h p q : ℕ} {s : Finset ℕ}
theorem small_error (hc : Cluster m R s) (hp : p ∈ s) :
    |step R p - weight R p| ≤ 2 := by
  obtain ⟨_,_,hb,hb',_⟩ := hc.bounds
  obtain ⟨h₁,h₂,h₃⟩ := hc.short p hp
  have hv : (weight R p:ℝ) = 2*(R:ℝ)-p := by
    rw [weight,Nat.cast_sub (show p ≤ 2*R by omega)]
    push_cast
    rfl
  have ht : ((p:ℝ)-R)^2 + 2 ≤ R := by
    have hh : (p-R)^2 + 2 ≤ R :=
      (Nat.add_le_add_right (Nat.pow_le_pow_left (show p-R ≤ width m by omega) 2) 2).trans hb'
    have hh' : ((↑(p-R) : ℝ))^2 + 2 ≤ R := by exact_mod_cast hh
    rwa [Nat.cast_sub h₂] at hh'
  apply approx R p _ 2 h₁.one_lt
  · rw [hv]
    linarith only [sq_nonneg ((p:ℝ)-R),Nat.cast_nonneg (α := ℝ) p]
  · rw [hv]
    linarith only [ht, show (R:ℝ) ≤ p by exact_mod_cast h₂]

theorem target_estimate (ht : Target m R h q s) (hle : h ≤ m*R) :
    (m+1)*h ≤ slack m * q ∧ R^2 ≤ (h+2*slack m)*(q-1) := by
  have he : (m+1)*h ≤ slack m * q := by
    calc
      _ ≤ (m+1)*(m*R) := Nat.mul_le_mul_left _ hle
      _ ≤ (m+1)*((m+1)*((m+1)*q)) := by
        apply Nat.mul_le_mul_left
        exact Nat.mul_le_mul (Nat.le_succ m) (ht.scale.le.trans (Nat.mul_le_mul_right q (Nat.le_succ m)))
      _ = slack m*q := by unfold slack; ring
  refine ⟨he,?_⟩
  have hg := ht.big
  have hl := ht.low
  have hh : h ≤ slack m * q := (Nat.le_mul_of_pos_left h (Nat.succ_pos m)).trans he
  have hz : slack m * 2 ≤ slack m * q := Nat.mul_le_mul_left _ hg
  rw [Nat.mul_sub,Nat.mul_one,Nat.add_mul, Nat.mul_assoc 2]
  omega

theorem target_error (ht : Target m R h q s) (hle : h ≤ m*R) :
    |step R q - h| ≤ 2*(slack m:ℝ) := by
  have ⟨hc,hu⟩ := target_estimate ht hle
  apply approx R q _ _ ht.big
  · have hb := ht.high.trans (Nat.add_le_add_left (hc.trans (show slack m*q ≤ 2*slack m*q by
      rw [Nat.mul_assoc]; omega)) _)
    exact_mod_cast hb
  · have hi : (R:ℝ)^2 ≤ ((h:ℝ)+2*(slack m:ℝ))*((↑(q-1):ℝ)) := by exact_mod_cast hu
    rwa [Nat.cast_sub (by have := ht.big; omega : 1 ≤ q),Nat.cast_one] at hi

theorem sum_cmp {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hab : b ≤ a) (hcd : d ≤ c) (hp : a*b = c*d)
    (hl : log a - log b < log c - log d) : a+b < c+d := by
  have ha := hb.trans_le hab
  have hc := hd.trans_le hcd
  have he : log a + log b = log c + log d := by
    rw [← Real.log_mul ha.ne' hb.ne', ← Real.log_mul hc.ne' hd.ne',hp]
  have h₁ : a < c := (Real.log_lt_log_iff ha hc).mp (by linarith)
  have h₂ : d < b := (Real.log_lt_log_iff hd hb).mp (by linarith)
  apply lt_of_mul_lt_mul_left _ ha.le
  nlinarith [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr (h₂.trans_le hab))]

theorem compare {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hp : a*b = c*d) (hl : |log a - log b| < |log c - log d|) : a+b < c+d := by
  rcases le_total b a with h|h <;> rcases le_total d c with k|k
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb h)),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hd k))] at hl
    exact sum_cmp hb hd h k hp hl
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb h)),
      abs_sub_comm (log c),abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hc k))] at hl
    rw [add_comm c d]
    exact sum_cmp hb hc h k (hp.trans (mul_comm _ _)) hl
  · rw [abs_sub_comm (log a),abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ha h)),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hd k))] at hl
    rw [add_comm a b]
    exact sum_cmp ha hd h k ((mul_comm _ _).trans hp) hl
  · rw [abs_sub_comm (log a),abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ha h)),
      abs_sub_comm (log c),abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hc k))] at hl
    rw [add_comm a b,add_comm c d]
    exact sum_cmp ha hc h k ((mul_comm _ _).trans (hp.trans (mul_comm _ _))) hl
end
end Frontier.Barrier
