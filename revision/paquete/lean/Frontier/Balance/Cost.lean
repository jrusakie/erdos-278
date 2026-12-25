import Frontier.Balance.Raw

/-! Recover the exact integer costs from logarithmic loads. -/
namespace Frontier.Balance
open Finset
open scoped Classical
noncomputable section
open Barrier Real Forcing
variable {J : Type} {s : Finset ℕ} {u v : J → ℕ} {a b : ℕ → J}

def bin (s : Finset ℕ) (b : ℕ → J) (i : J) := s.filter (fun p => b p = i)
def entry (s : Finset ℕ) (u : J → ℕ) (b : ℕ → J) (i : J) := u i * part s (bin s b i)

theorem amount_eq (hs : Independent s) (b : ℕ → J) (i : J) :
    amount s b i = log (part s ∅:ℝ) - log (part s (bin s b i):ℝ) := by
  rw [amount,log_part hs,log_part hs,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  have h := hs.large p hp
  have he : 1 < (p:ℝ) := by exact_mod_cast h
  by_cases hh : b p = i <;>
    simp [bin,hh,hp,w,step,Nat.cast_sub (le_of_lt h),log_div (by linarith : (p:ℝ) ≠ 0)
      (by linarith : (p:ℝ)-1 ≠ 0)]

theorem raw_exp (hs : Independent s) (hu : ∀ i, 0 < u i) (b : ℕ → J) (i : J) :
    exp (raw s u b i) * (part s ∅:ℝ) = 2*entry s u b i := by
  have h₀ := part_pos hs ∅
  have h₁ := part_pos hs (bin s b i)
  have h₂ : (0:ℝ) < u i := Nat.cast_pos.mpr (hu i)
  rw [raw,amount_eq hs,show ∀ x y z : ℝ, x - (y-z) = (x+z)-y from by intros; ring,exp_sub,exp_add,
    exp_log (by positivity : 0 < 2*(u i:ℝ)),exp_log h₁,exp_log h₀,entry,Nat.cast_mul]
  field_simp

variable [Fintype J]

def cost (s : Finset ℕ) (v : J → ℕ) (a : ℕ → J) := ∑ i, entry s v a i

theorem cost_le (hs : Independent s) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (h : cost s u b ≤ cost s v a) :
    ∑ i, exp (raw s u b i) ≤ ∑ i, exp (raw s v a i) := by
  apply le_of_mul_le_mul_right _ (part_pos hs ∅)
  rw [sum_mul,sum_mul]
  simp_rw [raw_exp hs hu,raw_exp hs hv]
  rw [← mul_sum,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  have he := Nat.cast_le (α := ℝ) |>.mpr h
  simpa only [cost,Nat.cast_sum] using he

theorem mass_le (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (h : ∏ i, v i ≤ ∏ i, u i) :
    ∑ i, raw s v a i ≤ ∑ i, raw s u b i := by
  rw [raw_sum,raw_sum]
  refine sub_le_sub ?_ le_rfl
  rw [← log_prod (fun i _ => (mul_pos (by norm_num : (0:ℝ) < 2) (Nat.cast_pos.mpr (hv i))).ne'),
    ← log_prod (fun i _ => (mul_pos (by norm_num : (0:ℝ) < 2) (Nat.cast_pos.mpr (hu i))).ne')]
  apply log_le_log (prod_pos fun i _ => mul_pos (by norm_num) (Nat.cast_pos.mpr (hv i)))
  rw [prod_mul_distrib,prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he := Nat.cast_le (α := ℝ) |>.mpr h
  simpa only [Nat.cast_prod] using he

end
end Frontier.Balance
