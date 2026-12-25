import Frontier.Alternative.Scale

/-! Eliminate one inequality by nonnegative integral combinations,
or extend a strict integral separator in the opposite direction. -/
namespace Frontier.Alternative
open Finset
open scoped Classical
noncomputable section
variable {J : Type*} {j : J} {a : Finset J} {s : Finset (J → ℤ)}
variable {f g : J → ℤ} {w : J → ℕ} {C : (J → ℤ) → Prop}

def test (a : Finset J) (w : J → ℕ) (f : J → ℤ) := ∑ k ∈ a, (w k : ℤ)*f k

def meet (j : J) (f g : J → ℤ) : J → ℤ := fun i => (-g j)*f i + f j*g i

def elim (j : J) (s : Finset (J → ℤ)) :=
  s.filter (fun f => f j ≤ 0) ∪
  ((s.filter (fun f => 0 < f j)) ×ˢ (s.filter (fun g => g j < 0))).image
    (fun p => meet j p.1 p.2)

def Stable (C : (J → ℤ) → Prop) :=
  ∀ f g, C f → C g → ∀ m n : ℤ, 0 < m → 0 < n → C (fun i => m*f i+n*g i)

theorem keep (hc : Stable C) (h : ∀ f ∈ s, C f) :
    ∀ x ∈ elim j s, C x ∧ x j ≤ 0 := by
  intro x hx
  rcases mem_union.mp hx with ha|ha
  · exact ⟨h _ (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  obtain ⟨⟨f,g⟩,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨hf,hg⟩ := mem_product.mp hp
  obtain ⟨hi,hj⟩ := mem_filter.mp hf
  obtain ⟨hi',hj'⟩ := mem_filter.mp hg
  exact ⟨hc f g (h _ hi) (h _ hi') _ _ (neg_pos.mpr hj') hj,
    le_of_eq (show meet j f g j = 0 by unfold meet;ring)⟩

theorem next (hc : Stable C) (j : J) : Stable (fun f => C f ∧ f j ≤ 0) := by
  rintro f g ⟨h,h'⟩ ⟨k,k'⟩ m n hm hn
  exact ⟨hc f g h k m n hm hn,add_nonpos (mul_nonpos_of_nonneg_of_nonpos hm.le h')
    (mul_nonpos_of_nonneg_of_nonpos hn.le k')⟩

theorem pairing (j : J) (a : Finset J) (w : J → ℕ) (f g : J → ℤ) :
    test a w (meet j f g) = (-g j)*test a w f + f j*test a w g := by
  rw [test,test,test,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by unfold meet; ring

theorem grow (hj : j ∉ a) (h : ∀ f ∈ elim j s, 0 < test a w f) :
    ∃ z, ∀ f ∈ s, 0 < test (insert j a) z f := by
  have ha (f) (hf : f ∈ s) (hh : f j ≤ 0) := h f (mem_union_left _ (mem_filter.mpr ⟨hf,hh⟩))
  have hb (f) (hf : f ∈ s) (g) (hg : g ∈ s) (h₁ : 0 < f j) (h₂ : g j < 0) :
      0 < (-g j)*test a w f + f j*test a w g := by
    rw [← pairing]
    exact h _ (mem_union_right _ (mem_image.mpr ⟨(f,g),mem_product.mpr
      ⟨mem_filter.mpr ⟨hf,h₁⟩,mem_filter.mpr ⟨hg,h₂⟩⟩,rfl⟩))
  obtain ⟨n,c,hc⟩ := lift (x := fun f : J → ℤ => f j) ha hb
  refine ⟨fun k => if k = j then c else n*w k,?_⟩
  intro f hf
  convert hc f hf using 1
  unfold test
  rw [sum_insert hj,mul_sum,add_comm]
  simp only [↓reduceIte]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [ite_eq_right (show k ≠ j from fun he => hj (he ▸ hk)),Nat.cast_mul,mul_assoc]

end
end Frontier.Alternative
