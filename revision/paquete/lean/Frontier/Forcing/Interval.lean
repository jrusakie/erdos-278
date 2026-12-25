import Frontier.Forcing.Slope

/-! A weak short-interval prime theorem, without the prime number theorem. -/
namespace Frontier.Forcing
open Finset Chebyshev
noncomputable section

theorem upper_psi : ∃ D : ℝ, ∀ x ≥ (0 : ℝ), ψ x ≤ 1.202*slope*x + D := by
  obtain ⟨X,hX,h⟩ := fit_large
  refine ⟨ψ X,?_⟩
  have easy (x : ℝ) (hx : 0 ≤ x) (hb : x ≤ X) : ψ x ≤ 1.202*slope*x + ψ X :=
    (psi_mono hb).trans (le_add_of_nonneg_left
      (mul_nonneg (mul_nonneg (by norm_num) slope_pos.le) hx))
  have aux (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (hn : x ≤ n) : ψ x ≤ 1.202*slope*x + ψ X := by
    induction n generalizing x with
    | zero => exact easy x hx (by norm_num at hn; linarith)
    | succ n ih =>
      rw [Nat.cast_succ] at hn
      rcases le_total x X with he|he
      · exact easy x hx he
      have ht := ih (x/6) (by linarith) (by linarith)
      linarith [psi_le_next x,(h x he).2,mul_nonneg slope_pos.le hx]
  intro x hx
  exact aux ⌈x⌉₊ x hx (Nat.le_ceil _)

theorem spread : ∃ X : ℝ, 100 ≤ X ∧ ∀ x ≥ X, θ x < θ (1.21*x) := by
  obtain ⟨D,hD⟩ := upper_psi
  obtain ⟨X,hX,hF⟩ := fit_large
  obtain ⟨c,hc⟩ := psi_sub_theta_le_mul_sqrt
  let δ := 0.002*slope
  have hδ : 0 < δ := mul_pos (by norm_num) slope_pos
  refine ⟨max 100 (max X (max (D/δ) ((c/δ)^2))),le_max_left _ _,?_⟩
  intro x hx
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hx
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  obtain ⟨h₅,h₆⟩ := max_le_iff.mp h₄
  rw [div_le_iff₀ hδ] at h₅
  have hx' : 0 < x := by linarith
  have hpos : 0 ≤ 1.21*x := by linarith
  have he : c ≤ Real.sqrt (1.21*x) * δ := by
    rw [← div_le_iff₀ hδ]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have ht := mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg (1.21*x))
  rw [mul_right_comm,Real.mul_self_sqrt hpos] at ht
  have ha := (hF (1.21*x) (by linarith)).1
  unfold δ at h₅ ht
  linarith [hc (1.21*x),F_le (1.21*x),theta_le_psi x,hD x hx'.le,mul_pos slope_pos hx']

theorem prime_between :
    ∃ X : ℝ, 100 ≤ X ∧ ∀ x ≥ X, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p:ℝ) ≤ 1.21*x := by
  obtain ⟨X,hX,h⟩ := spread
  refine ⟨X,hX,fun x hx => ?_⟩
  by_contra! hh
  have he : {p ∈ Ioc 0 ⌊1.21*x⌋₊ | p.Prime} = {p ∈ Ioc 0 ⌊x⌋₊ | p.Prime} := by
    ext p
    have hp : 0 ≤ x := by linarith
    simp only [mem_filter,mem_Ioc,Nat.le_floor_iff hp,Nat.le_floor_iff
      (show 0 ≤ 1.21*x by linarith)]
    constructor
    · rintro ⟨⟨ha,hb⟩,hc⟩
      exact ⟨⟨ha,le_of_not_gt (fun h => (hh p hc h).not_ge hb)⟩,hc⟩
    · rintro ⟨⟨ha,hb⟩,hc⟩
      exact ⟨⟨ha,by linarith⟩,hc⟩
  have ht := h x hx
  rw [theta,theta,he] at ht
  exact (lt_irrefl _ ht)

end
end Frontier.Forcing
