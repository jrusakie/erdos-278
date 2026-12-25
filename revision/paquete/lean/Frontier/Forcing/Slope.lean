import Frontier.Forcing.Chebyshev

/-! First-order estimates for the logarithmic factorial, with an explicit
remainder. The elementary tangent inequality is enough. -/
namespace Frontier.Forcing
open Finset Real
noncomputable section

def mainTerm (x : ℝ) := x*log x-x

theorem increment {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y-x)*log x ≤ mainTerm y - mainTerm x ∧
    mainTerm y - mainTerm x ≤ (y-x)*log y := by
  have ha (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : b*(log a-log b) ≤ a-b := by
    have hh := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [log_div ha.ne' hb.ne',le_sub_iff_add_le,le_div_iff₀ hb] at hh
    linarith
  unfold mainTerm
  constructor <;> linarith [ha x y hx hy,ha y x hy hx]

theorem nat_bound (n : ℕ) (hn : 0 < n) :
    mainTerm n + 1 ≤ logs n ∧ logs n ≤ mainTerm n + 1 + log n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n.eq_zero_or_pos with rfl|hp
    · norm_num [logs,mainTerm]
    have he : logs (n+1) = logs n + log (↑(n+1 : ℕ) : ℝ) := sum_range_succ _ _
    have hi := increment (Nat.cast_pos.mpr hp : (0 : ℝ) < n) (show (0:ℝ) < n+1 by positivity)
    rw [he,Nat.cast_succ]
    constructor <;> linarith [ih hp]

theorem real_bound {x : ℝ} (hx : 1 ≤ x) :
    mainTerm x + 1 - log x ≤ G x ∧ G x ≤ mainTerm x + 1 + log x := by
  let k := ⌊x⌋₊
  have hp : (1:ℝ) ≤ k := by
    have he : 1 ≤ k := Nat.le_floor (by simpa using hx)
    exact_mod_cast he
  have h₀ : (0:ℝ) < k := by linarith
  have h₁ : (k : ℝ) ≤ x := Nat.floor_le (by linarith)
  have h₂ : x < (k : ℝ)+1 := Nat.lt_floor_add_one _
  have hn := nat_bound k (Nat.cast_pos.mp h₀)
  have hi := increment h₀ (show 0 < x by linarith)
  have hl := log_nonneg hp
  have hu := log_nonneg hx
  change _ ≤ logs k ∧ logs k ≤ _
  constructor
  · linarith [mul_nonneg (show 0 ≤ (k:ℝ)+1-x by linarith) hu]
  · linarith [mul_nonneg (sub_nonneg.mpr h₁) hl,log_le_log h₀ h₁]

def slope := log 2 / 2 + log 3 / 3 + log 5 / 5 - log 30 / 30

theorem slope_pos : 0 < slope := by
  have he : log 30 = log 2 + log 3 + log 5 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0),
      ← log_mul (by norm_num) (by norm_num : (5:ℝ) ≠ 0)]
    norm_num
  rw [slope,he]
  linarith [log_pos (by norm_num : (1:ℝ)<2),log_pos (by norm_num : (1:ℝ)<3),
    log_pos (by norm_num : (1:ℝ)<5)]

theorem fitted {x : ℝ} (hx : 30 ≤ x) :
    slope*x - 1 - 5*log x ≤ F x ∧ F x ≤ slope*x - 1 + 5*log x := by
  have he : mainTerm x - mainTerm (x/2) - mainTerm (x/3) - mainTerm (x/5) +
      mainTerm (x/30) = slope*x := by
    unfold mainTerm slope
    simp only [log_div (by linarith : x ≠ 0) (by norm_num : (2:ℝ)≠0),
      log_div (by linarith : x ≠ 0) (by norm_num : (3:ℝ)≠0),
      log_div (by linarith : x ≠ 0) (by norm_num : (5:ℝ)≠0),
      log_div (by linarith : x ≠ 0) (by norm_num : (30:ℝ)≠0)]
    ring
  have h (y : ℝ) (hy : 1 ≤ y) (hle : y ≤ x) :
      mainTerm y + 1 - log x ≤ G y ∧ G y ≤ mainTerm y + 1 + log x := by
    have hl := log_le_log (by linarith : 0 < y) hle
    constructor <;> linarith [real_bound hy]
  have h₁ := h x (by linarith) le_rfl
  have h₂ := h (x/2) (by linarith) (by linarith)
  have h₃ := h (x/3) (by linarith) (by linarith)
  have h₅ := h (x/5) (by linarith) (by linarith)
  have h₃₀ := h (x/30) (by linarith) (by linarith)
  unfold F
  constructor <;> linarith

theorem fit_large :
    ∃ X : ℝ, 30 ≤ X ∧ ∀ x ≥ X, 0.999*slope*x ≤ F x ∧ F x ≤ 1.001*slope*x := by
  let ε := slope / 10000
  have hp : 0 < ε := div_pos slope_pos (by norm_num)
  refine ⟨max 30 ((1+|log ε|)/ε), le_max_left _ _, ?_⟩
  intro x hx
  obtain ⟨hl,hu⟩ := max_le_iff.mp hx
  have hx' : 0 < x := by linarith
  have ht := log_le_sub_one_of_pos (mul_pos hp hx')
  rw [log_mul hp.ne' hx'.ne'] at ht
  rw [div_le_iff₀ hp] at hu
  have hm := neg_le_abs (log ε)
  have h := fitted hl
  have hs : ε * x = slope*x/10000 := by unfold ε; ring
  constructor <;> linarith [abs_nonneg (log ε)]

end
end Frontier.Forcing
