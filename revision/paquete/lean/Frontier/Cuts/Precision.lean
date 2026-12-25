import Frontier.Cuts.Protected

/-! Scale by the square of a common lower bound. The error
budget is in terms of the width B of the modulus interval. -/
namespace Frontier.Cuts
open Finset Six Compact Peel
open scoped Classical
noncomputable section

variable {r N B : ℕ} {F : Fin r → Fin r → Prop} {n a b : Fin r → ℕ}
variable {i j k : Fin r} {e : Fin r × Fin r}

theorem close {x y u v : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hu : x ≤ u) (hv : x ≤ v) (hu' : u ≤ x+y) (hv' : v ≤ x+y) :
    x^2 * (2/(u*v)) ≤ 2 ∧ 2*x-4*y ≤ x^3 * (2/(u*v)) := by
  have hp := mul_pos (hx.trans_le hu) (hx.trans_le hv)
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hp,le_div_iff₀ hp]
  constructor
  · linarith only [mul_le_mul hu hv hx.le (hx.trans_le hu).le]
  rcases le_total (2*x-4*y) 0 with ht|ht
  · exact (mul_nonpos_of_nonpos_of_nonneg ht hp.le).trans (by positivity)
  have he := mul_le_mul hu' hv' (hx.trans_le hv).le (by positivity)
  refine (mul_le_mul_of_nonneg_left he ht).trans ?_
  linarith only [show 0 ≤ 6*x*y^2+4*y^3 by positivity]

theorem Model.precision (h : Model F n N B) (he : e ∈ pending F a) :
    (N:ℝ)^2 * share n (joint n (paint a) e) ≤ 2 ∧
    2*(N:ℝ) ≤ (N:ℝ)^3 * share n (solo n (paint a) e) + 2*(2*(B:ℝ)+2*r) := by
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr h.pos
  have hh (i : Fin r) : (n i:ℝ) ≤ (N:ℝ)+B := by exact_mod_cast h.high i
  have hc := close hp (Nat.cast_nonneg B) (Nat.cast_le.mpr (h.low e.1))
    (Nat.cast_le.mpr (h.low e.2)) (hh _) (hh _)
  rw [← h.pair he] at hc
  refine ⟨hc.1,?_⟩
  have hu := mul_le_mul_of_nonneg_left (h.discard he) (pow_pos hp 3).le
  have hv : (N:ℝ)^3 * ((r:ℝ)*(4/(N:ℝ)^3)) = 4*r := by
    rw [mul_left_comm,mul_div_cancel₀ _ (pow_pos hp _).ne',mul_comm]
  rw [mul_add,hv] at hu
  linarith only [hu,hc.2]

def score (n : Fin r → ℕ) (N : ℕ) (ρ : ℝ) := (N:ℝ)^2 * (mass n - ρ)

theorem Model.up (h : Model F n N B) (a : Fin r → ℕ) :
    score n N (fraction n (paint a) univ) ≤ uncut F a := by
  have hh : (N:ℝ)^2 * (2 * (mass n - fraction n (paint a) univ)) ≤
      (uncut F a:ℝ) * 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (h.bounds a).2 (by positivity)) ?_
    rw [mul_sum,uncut,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro e he
    exact (h.precision he).1
  unfold score
  linarith only [hh]

end
end Frontier.Cuts
