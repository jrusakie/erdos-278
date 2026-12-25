import Frontier.Reserve.Upper

/-! A group carrying a fixed fraction of the logarithmic mass must
have positive relative width. -/
namespace Frontier.Reserve
open Finset Real
open scoped Classical
noncomputable section

theorem log_small {u : ℝ} (hu : 0 < u) : ∃ X : ℝ, ∀ x ≥ X, 3*log (1024*x) ≤ u*x := by
  let v := u/6
  have hv : 0 < v := by unfold v; positivity
  refine ⟨max 1 ((log 1024-log v)/v),?_⟩
  intro x hx
  obtain ⟨ha,hb⟩ := max_le_iff.mp hx
  have hp : 0 < x := by linarith
  rw [div_le_iff₀ hv] at hb
  have hh := log_le_sub_one_of_pos (mul_pos hv hp)
  rw [Real.log_mul hv.ne' hp.ne'] at hh
  rw [Real.log_mul (by norm_num) hp.ne']
  have he : v*x = u*x/6 := by unfold v; ring
  linarith

theorem thin {u : ℝ} (hu : 0 < u) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ b*(log 1024 - log b + 1) ≤ u := by
  let C := 1+64/u
  have hc : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have hc' : 0 < C := by linarith
  let b := 1/C^2
  have hb : 0 < b := by unfold b; positivity
  have he : log 1024 - log b = 2*log (32*C) := by
    conv_lhs => lhs; rw [show (1024:ℝ) = 32^2 by norm_num]
    rw [show b = 1/C^2 from rfl,log_div (by norm_num) (by positivity),
      log_one,log_pow,log_pow,log_mul (by norm_num) hc'.ne']
    norm_num
    ring
  refine ⟨b,hb,div_le_one_of_le₀ (one_le_pow₀ hc) (by positivity),?_⟩
  apply le_trans (b := b*(64*C))
  · exact mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos (by positivity : 0 < 32*C)]) hb.le
  have hC : u*C = u+64 := by unfold C; field_simp
  rw [show b = 1/C^2 from rfl,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < C^2)]
  nlinarith [congrArg (· * C) hC,mul_pos hu hc']

theorem narrow {u : ℝ} (hu : 0 < u) :
    ∃ b X : ℝ, 0 < b ∧ ∀ x ≥ X, ∀ s : Finset ℕ,
      (∀ p ∈ s, p.Prime ∧ x < p ∧ (p:ℝ) ≤ 512*x) → u*x < mass s →
        ∃ p ∈ s, ∃ q ∈ s, (p:ℝ) + b*x ≤ q := by
  obtain ⟨b,hb,hle,he⟩ := thin (half_pos hu)
  obtain ⟨X,hX⟩ := log_small (half_pos hu)
  refine ⟨b/2,max 2 (max X (1/b)),half_pos hb,?_⟩
  intro x hx s hs hm
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hx
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  rw [div_le_iff₀ hb] at h₄
  have hp : 0 < x := by linarith
  have hy : s.Nonempty := by
    by_contra! h
    rw [h,mass,sum_empty] at hm
    exact hm.not_ge (mul_pos hu hp).le
  obtain ⟨p,hp',h₀⟩ := exists_min_image s (fun p => (p:ℝ)) hy
  have hg := mul_le_mul_of_nonneg_right hle hp.le
  obtain ⟨_,hl,hh⟩ := hs p hp'
  by_contra! hn
  have hx' := short_bound (a := (p:ℝ)-b*x/2) (b := b*x) (x := 1024*x)
    (by linarith) (by linarith) (by linarith) s (by
      intro q hq
      obtain ⟨h₅,h₆,_⟩ := hs q hq
      exact ⟨h₅,by linarith [h₀ q hq],by linarith,by linarith [hn p hp' q hq]⟩)
  rw [log_mul (by norm_num) hp.ne',log_mul hb.ne' hp.ne'] at hx'
  have ht := hX x h₃
  rw [log_mul (by norm_num) hp.ne'] at ht
  linarith [mul_le_mul_of_nonneg_right he hp.le]

end
end Frontier.Reserve
