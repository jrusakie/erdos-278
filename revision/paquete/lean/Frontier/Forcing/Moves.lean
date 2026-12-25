import Frontier.Forcing.Stage

namespace Frontier.Forcing
open Finset Barrier
open scoped Classical
noncomputable section

def Window (X : ℕ) :=
  100 ≤ X ∧ ∀ x : ℝ, X ≤ x → ∃ q : ℕ, q.Prime ∧ x < q ∧ (q : ℝ) ≤ 1.21*x

variable {c s a : Finset ℕ} {X q : ℕ}

theorem seek (h : Stage c a X s) (hX : Window X) (k : ℝ) (hk : 1.01 ≤ k)
    (hu : k ≤ 1.63) :
    ∃ q, Move s a q ∧ k < (q:ℝ)*g s a ∧ (q:ℝ)*g s a ≤ 1.21*k ∧
      1 ≤ w q*q ∧ w q*((q:ℝ)-1) ≤ 1 := by
  have hp := h.pos
  have hm : 100 ≤ (X:ℝ) := by exact_mod_cast hX.1
  have hr : g s a < 0.01 := by
    linarith [h.start,mul_le_mul_of_nonneg_right hm hp.le]
  obtain ⟨q,hq,h₁,h₂⟩ := hX.2 (k / g s a)
    ((le_div_iff₀ hp).mpr (by linarith [h.start]))
  rw [div_lt_iff₀ hp] at h₁
  rw [← mul_div_assoc,le_div_iff₀ hp] at h₂
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq.one_lt
  obtain ⟨hw,hh⟩ := price hq.one_lt
  rw [div_le_iff₀ (by linarith : 0 < (q:ℝ))] at hw
  rw [le_div_iff₀ (by linarith : 0 < (q:ℝ)-1)] at hh
  refine ⟨q,⟨hq,by linarith,by linarith,?_,?_⟩,h₁,h₂,hw,hh⟩
  · apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ (q:ℝ))
    linarith
  · apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ (q:ℝ)-1)
    linarith

theorem large (h : Stage c a X s) (hX : Window X) :
    ∃ q, Move s a q ∧ 0.81 * g s a < w q := by
  obtain ⟨q,hq,_,h₁,h₂,_⟩ := seek h hX 1.01 le_rfl (by norm_num)
  refine ⟨q,hq,?_⟩
  apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (α := ℝ) q)
  linarith

theorem small (h : Stage c a X s) (hX : Window X) :
    ∃ q, Move s a q ∧ w q < 0.62 * g s a := by
  obtain ⟨q,hq,h₁,_,_,h₂⟩ := seek h hX 1.63 (by norm_num) le_rfl
  have hh : 1 < (q:ℝ) := by exact_mod_cast hq.prime.one_lt
  have hm : 100 ≤ (X:ℝ) := by exact_mod_cast hX.1
  have hr := mul_le_mul_of_nonneg_right hm h.pos.le
  refine ⟨q,hq,?_⟩
  apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ (q:ℝ)-1)
  linarith [h.start]

end
end Frontier.Forcing
