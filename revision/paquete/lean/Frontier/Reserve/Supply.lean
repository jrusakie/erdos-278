import Frontier.Reserve.Tune
import Mathlib.Analysis.SpecialFunctions.Exp

/-! A multiplicatively fine supply at large scales, with room to
exclude all earlier corrections as well as a protected integer. -/
namespace Frontier.Reserve
open Finset Real
open scoped Classical
noncomputable section
open Filter Forcing

def Supply (R : ℕ → Prop) (η A B X : ℝ) :=
  ∀ x ≥ X, ∀ N : ℕ, 0 < N → log N ≤ B*(log x)^2 →
    ∀ y : ℝ, x ≤ A*y → ∃ t : ℕ, Clean R N t ∧ y < t ∧ (t:ℝ) ≤ (1+η)*y

theorem supply {R : ℕ → Prop} (hr : Bands R) {η A : ℝ} (he : 0 < η) (ha : 0 < A) (B : ℝ) :
    ∃ X : ℝ, 1 ≤ X ∧ Supply R η A B X := by
  obtain ⟨m,X,hX,h⟩ := multiplier hr he
  have ha' := (tendsto_exp_div_pow_atTop (3*(m+1))).eventually
    (eventually_ge_atTop (A*512^m))
  obtain ⟨T,ht⟩ := eventually_atTop.1 ha'
  let v := max 1 (max T (max X (B/slope)))
  have hv : 1 ≤ v := le_max_left _ _
  refine ⟨exp v,one_le_exp_iff.mpr (by linarith),?_⟩
  intro x hx N hn hb y hy
  have hp := (exp_pos v).trans_le hx
  have hl := (le_log_iff_exp_le hp).mpr hx
  have h₁ := hv.trans hl
  obtain ⟨h₂,h₃⟩ := max_le_iff.mp (max_le_iff.mp hl).2
  obtain ⟨h₄,h₅⟩ := max_le_iff.mp h₃
  have hle : X ≤ (log x)^3 := h₄.trans (le_self_pow₀ h₁ (by decide))
  apply h _ hle N hn _ y
  · have hh : A*512^m ≤ exp (log x) / (log x)^(3*(m+1)) := ht _ h₂
    have hh' : 0 < log x := by linarith
    rw [exp_log hp,le_div_iff₀ (by positivity),pow_mul,pow_succ'] at hh
    apply le_of_mul_le_mul_left _ ha
    rw [mul_pow]
    linarith
  · rw [div_le_iff₀ slope_pos] at h₅
    refine hb.trans ?_
    rw [show (log x)^3 = log x*(log x)^2 from by ring]
    linarith [mul_le_mul_of_nonneg_right h₅ (sq_nonneg (log x))]

end
end Frontier.Reserve
