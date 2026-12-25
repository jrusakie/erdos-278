import Frontier.Rays.System

/-! No optimization oracle or bound on cell values. A linear
numerator over positive mass has a ray no worse than any proposed
feasible value. Zero-mass rays do not need to be normalized. -/
namespace Frontier.Rays
open Finset
open scoped Classical
noncomputable section
variable {J : Type*} {s : Finset (J → ℕ)} {f g : (J → ℕ) → ℤ} {x : J → ℕ}
variable {N M : (J → ℕ) → ℕ} {c : ℕ}

def Rate (N : (J → ℕ) → ℕ) := ∀ m n x y, N (mix m n x y) = m*N x + n*N y

theorem ratio (h : Models x s)
    (hn : Rate N) (hm : Rate M) (hx : 0 < M x) (hc : N x ≤ c*M x) :
    ∃ i ∈ s, 0 < M i ∧ N i ≤ c*M i := by
  obtain ⟨B,hB,hb⟩ := Alternative.limit s (fun i => (M i : ℤ))
  let C := fun i => B*((N i : ℤ)-(c : ℤ)*M i)-M i
  have hf : Form C := by
    intro m n z w
    unfold C
    rw [hn,hm]
    push_cast
    ring
  by_contra! hneg
  have ha : ∀ i ∈ s, 0 ≤ C i := by
    intro i hi
    unfold C
    by_cases hz : 0 < M i
    · have h₁ : (c : ℤ)*M i < (N i : ℤ) := by exact_mod_cast hneg i hi hz
      have h₂ : (1:ℤ) ≤ (N i : ℤ)-(c : ℤ)*M i := by omega
      have h₃ := mul_le_mul_of_nonneg_left h₂ hB.le
      have h₄ := (le_abs_self (M i : ℤ)).trans_lt (hb i hi)
      omega
    rw [show M i = 0 by omega]
    simp only [Nat.cast_zero,mul_zero,sub_zero]
    exact mul_nonneg hB.le (Int.natCast_nonneg _)
  have he := h C hf ha
  have h₀ : (N x : ℤ) ≤ (c : ℤ)*M x := by exact_mod_cast hc
  have ht := mul_nonpos_of_nonneg_of_nonpos hB.le (sub_nonpos.mpr h₀)
  unfold C at he
  omega

end
end Frontier.Rays
