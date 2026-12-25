import Frontier.Orbit.Prices

/-! Lifting a strict integer separator across one eliminated
coordinate. The rational upper endpoint is approached from below. -/
namespace Frontier.Alternative
open Finset
open scoped Classical
noncomputable section
variable {I : Type*} {s : Finset I} {x h : I → ℤ}

theorem upper (hneg : ∃ j ∈ s, x j < 0) (h : I → ℤ) :
    ∃ j ∈ s, x j < 0 ∧ ∀ i ∈ s, x i < 0 → 0 ≤ (-x j)*h i + x i*h j := by
  let t := s.filter (fun i => x i < 0)
  have ht : t.Nonempty := by
    obtain ⟨j,hj,hx⟩ := hneg
    exact ⟨j,mem_filter.mpr ⟨hj,hx⟩⟩
  obtain ⟨j,hj,hle⟩ := exists_min_image t (fun i => (h i : ℝ) / (-x i : ℝ)) ht
  obtain ⟨hs,hx⟩ := mem_filter.mp hj
  refine ⟨j,hs,hx,?_⟩
  intro i hi hy
  have ha : 0 < -(x j : ℝ) := neg_pos.mpr (by exact_mod_cast hx)
  have hb : 0 < -(x i : ℝ) := neg_pos.mpr (by exact_mod_cast hy)
  have hh := (div_le_div_iff₀ ha hb).mp (hle i (mem_filter.mpr ⟨hi,hy⟩))
  have hk : (h j) * (-x i) ≤ (h i) * (-x j) := by exact_mod_cast hh
  linarith

theorem limit (s : Finset I) (h : I → ℤ) : ∃ D : ℤ, 0 < D ∧ ∀ i ∈ s, |h i| < D := by
  let z := ∑ i ∈ s, |h i|
  have hz : 0 ≤ z := sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨z+1,by omega,?_⟩
  intro i hi
  have he : |h i| ≤ z := single_le_sum (f := fun j => |h j|) (fun _ _ => abs_nonneg _) hi
  omega

theorem lift
    (hs : ∀ i ∈ s, x i ≤ 0 → 0 < h i)
    (ht : ∀ i ∈ s, ∀ j ∈ s, 0 < x i → x j < 0 → 0 < (-x j)*h i + x i*h j) :
    ∃ n c : ℕ, ∀ i ∈ s, 0 < (n : ℤ)*h i + (c : ℤ)*x i := by
  by_cases hneg : ∃ j ∈ s, x j < 0
  · obtain ⟨j,hj,hy,hu⟩ := upper hneg h
    obtain ⟨D,hD,hbound⟩ := limit s x
    have hc : 0 ≤ D*h j-1 := by have := mul_pos hD (hs j hj hy.le); omega
    have hn : 0 ≤ D*(-x j) := (mul_pos hD (neg_pos.mpr hy)).le
    refine ⟨(D*(-x j)).toNat,(D*h j-1).toNat,?_⟩
    intro i hi
    rw [Int.toNat_of_nonneg hn,Int.toNat_of_nonneg hc,
      show D*(-x j)*h i + (D*h j-1)*x i = D*((-x j)*h i+x i*h j)-x i by ring]
    rcases lt_trichotomy (x i) 0 with h₁|h₁|h₁
    · have h₂ := mul_nonneg hD.le (hu i hi h₁)
      omega
    · rw [h₁,zero_mul,add_zero,sub_zero]
      exact mul_pos hD (mul_pos (neg_pos.mpr hy) (hs i hi h₁.le))
    · have h₂ : 1 ≤ (-x j)*h i+x i*h j := ht i hi j hj h₁ hy
      have h₃ := mul_le_mul_of_nonneg_left h₂ hD.le
      have h₄ := (le_abs_self (x i)).trans_lt (hbound i hi)
      linarith
  obtain ⟨D,hD,hbound⟩ := limit s h
  refine ⟨1,D.toNat,?_⟩
  intro i hi
  rw [Int.toNat_of_nonneg hD.le,Int.natCast_one,one_mul]
  have hx : 0 ≤ x i := le_of_not_gt (fun hm => hneg ⟨i,hi,hm⟩)
  rcases hx.eq_or_lt with he|he
  · rw [← he,mul_zero,add_zero]
    exact hs i hi he.ge
  have he' : (1:ℤ) ≤ x i := he
  have hi' := mul_le_mul_of_nonneg_left he' hD.le
  have hl := (abs_lt.mp (hbound i hi)).1
  linarith

end
end Frontier.Alternative
