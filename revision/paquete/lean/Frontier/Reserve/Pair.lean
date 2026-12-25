import Frontier.Reserve.Narrow
import Mathlib.Combinatorics.Pigeonhole

/-! Obtain two fresh primes with a ratio in a fixed small interval
strictly above one. -/
namespace Frontier.Reserve
open Finset Real
open scoped Classical
noncomputable section
open Forcing
variable {R : ℕ → Prop}

theorem pairs (hr : Bands R) {η : ℝ} (he : 0 < η) :
    ∃ b X : ℝ, 0 < b ∧ 1 ≤ X ∧ ∀ x ≥ X, ∀ N : ℕ, 0 < N → log N ≤ slope*x →
      ∃ p q : ℕ, Fresh R N p ∧ Fresh R N q ∧ (q:ℝ) ≤ 512*x ∧
        (1+b)*p ≤ q ∧ (q:ℝ) ≤ (1+η)*p := by
  obtain ⟨l,hl⟩ := exists_nat_gt (512/η)
  have hl' : 0 < (l:ℝ) := lt_trans (by positivity) hl
  obtain ⟨b,X,hb,hn⟩ := narrow (div_pos slope_pos hl')
  obtain ⟨Y,hy,hs⟩ := supplies hr
  refine ⟨b/512,max X Y,by positivity,hy.trans (le_max_right _ _),?_⟩
  intro x hx N hN hlog
  obtain ⟨ha,hc⟩ := max_le_iff.mp hx
  have hp : 0 < x := by linarith
  obtain ⟨s,hm,hw⟩ := hs x hc N hN hlog
  let f (p : ℕ) := ⌊(p:ℝ)/(η*x)⌋₊
  have hd : 0 < η*x := mul_pos he hp
  have hf (p) (h : p ∈ s) : f p ∈ range l := by
    rw [mem_range]
    have hu : (p:ℝ)/(η*x) < l := by
      rw [div_lt_iff₀ hd]
      rw [div_lt_iff₀ he] at hl
      linarith [mul_lt_mul_of_pos_right hl hp,(hw p h).2.2]
    exact_mod_cast ((Nat.floor_le (by positivity : 0 ≤ (p:ℝ)/(η*x))).trans_lt hu)
  have hg : (range l).card • (slope/l * x) < ∑ p ∈ s, log (p:ℝ) := by
    rw [card_range,nsmul_eq_mul,← mul_assoc,mul_div_cancel₀ _ hl'.ne']
    exact hm
  obtain ⟨a,_,hz⟩ := exists_lt_sum_fiber_of_maps_to_of_nsmul_lt_sum hf hg
  obtain ⟨p,hp',q,hq',hle⟩ := hn x ha (s.filter fun p => f p = a)
    (fun p h => ⟨(hw p (mem_filter.mp h).1).1.1,(hw p (mem_filter.mp h).1).2⟩) hz
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hp'
  obtain ⟨h₃,h₄⟩ := mem_filter.mp hq'
  have ht : (f q : ℝ) ≤ (p:ℝ)/(η*x) := by
    rw [h₄,← h₂]
    exact Nat.floor_le (by positivity)
  have hh : (q:ℝ)/(η*x) < f q + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hd] at ht
  rw [div_lt_iff₀ hd] at hh
  exact ⟨p,q,(hw p h₁).1,(hw q h₃).1,(hw q h₃).2.2,
    by linarith [mul_le_mul_of_nonneg_left (hw p h₁).2.2 hb.le],
    by linarith [mul_lt_mul_of_pos_left (hw p h₁).2.1 he]⟩

theorem single (hr : Bands R) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x ≥ X, ∀ N : ℕ, 0 < N → log N ≤ slope*x →
      ∃ p : ℕ, Fresh R N p ∧ x < p ∧ (p:ℝ) ≤ 512*x := by
  obtain ⟨X,hX,h⟩ := supplies hr
  refine ⟨X,hX,fun x hx N hn hb => ?_⟩
  obtain ⟨s,hs,hh⟩ := h x hx N hn hb
  have hn : s.Nonempty := by
    by_contra! h
    rw [h,mass,sum_empty] at hs
    exact hs.not_ge (mul_pos slope_pos (by linarith : 0 < x)).le
  obtain ⟨p,hp⟩ := hn
  exact ⟨p,hh p hp⟩

end
end Frontier.Reserve
