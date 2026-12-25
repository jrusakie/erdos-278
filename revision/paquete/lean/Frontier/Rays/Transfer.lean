import Frontier.Rays.Cut

/-! A weak linear inequality holding on the surviving rays lifts
to the old rays with a nonnegative multiplier on the new constraint. -/
namespace Frontier.Rays
open Finset
open scoped Classical
noncomputable section
variable {J : Type*} {s : Finset (J → ℕ)} {f g : (J → ℕ) → ℤ} {x : J → ℕ}

theorem extend (hg : Form g) (h : ∀ i ∈ cut f s, 0 ≤ g i) :
    ∃ a b : ℤ, 0 < a ∧ 0 ≤ b ∧ ∀ i ∈ s, 0 ≤ a*g i + b*f i := by
  have ha (i) (hi : i ∈ s) (hh : f i ≤ 0) :=
    h i (mem_union_left _ (mem_filter.mpr ⟨hi,hh⟩))
  by_cases hn : ∃ j ∈ s, f j < 0
  · obtain ⟨j,hj,hx,hb⟩ := Alternative.upper hn g
    refine ⟨-f j,g j,neg_pos.mpr hx,ha j hj hx.le,?_⟩
    intro i hi
    rw [mul_comm (g j)]
    rcases lt_trichotomy (f i) 0 with he|he|he
    · exact hb _ hi he
    · rw [he,zero_mul,add_zero]
      exact mul_nonneg (neg_pos.mpr hx).le (ha i hi he.le)
    rw [← expand hg he hx]
    exact h _ (mem_union_right _ (mem_image.mpr ⟨(i,j),mem_product.mpr
      ⟨mem_filter.mpr ⟨hi,he⟩,mem_filter.mpr ⟨hj,hx⟩⟩,rfl⟩))
  obtain ⟨D,hD,hb⟩ := Alternative.limit s g
  refine ⟨1,D,by decide,hD.le,?_⟩
  intro i hi
  rw [one_mul]
  have hx : 0 ≤ f i := le_of_not_gt (fun hm => hn ⟨i,hi,hm⟩)
  rcases hx.eq_or_lt with he|he
  · rw [← he,mul_zero,add_zero]
    exact ha i hi he.ge
  have he' : (1:ℤ) ≤ f i := he
  have hi' := mul_le_mul_of_nonneg_left he' hD.le
  have hl := (abs_lt.mp (hb i hi)).1
  linarith

def Models (x : J → ℕ) (s : Finset (J → ℕ)) :=
  ∀ g, Form g → (∀ i ∈ s, 0 ≤ g i) → 0 ≤ g x

theorem transfer (hf : Form f) (h : Models x s) (hx : f x ≤ 0) : Models x (cut f s) := by
  intro g hg h₁
  obtain ⟨a,b,ha,hb,hc⟩ := extend hg h₁
  have hm : Form (fun i => a*g i + b*f i) := by
    intro m n z w
    dsimp only
    rw [hg,hf]
    ring
  have he := h _ hm hc
  by_contra! hneg
  exact he.not_gt (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha hneg)
    (mul_nonpos_of_nonneg_of_nonpos hb hx))

end
end Frontier.Rays
