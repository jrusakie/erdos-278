import Frontier.Alternative.Scale

/-! Intersect a cone of nonnegative rays with one additional
homogeneous half-space. Work throughout with integers. -/
namespace Frontier.Rays
open Finset
open scoped Classical
noncomputable section
variable {J : Type*} {s : Finset (J → ℕ)} {f g : (J → ℕ) → ℤ} {x : J → ℕ}

def mix (m n : ℕ) (x y : J → ℕ) : J → ℕ := fun i => m*x i + n*y i

def Form (f : (J → ℕ) → ℤ) := ∀ m n x y,
  f (mix m n x y) = (m : ℤ)*f x + (n : ℤ)*f y

def cross (f : (J → ℕ) → ℤ) (x y : J → ℕ) := mix (-f y).toNat (f x).toNat x y

def cut (f : (J → ℕ) → ℤ) (s : Finset (J → ℕ)) :=
  s.filter (fun x => f x ≤ 0) ∪
  ((s.filter (fun x => 0 < f x)) ×ˢ (s.filter (fun y => f y < 0))).image
    (fun p => cross f p.1 p.2)

theorem expand (hg : Form g) {x y : J → ℕ} (hx : 0 < f x) (hy : f y < 0) :
    g (cross f x y) = (-f y)*g x + f x*g y := by
  rw [cross,hg,Int.toNat_of_nonneg (neg_pos.mpr hy).le,Int.toNat_of_nonneg hx.le]

theorem keep (hf : Form f) (h : ∀ i ∈ s, f i ≤ 0)
    (hy : x ∈ cut g s) : f x ≤ 0 := by
  rcases mem_union.mp hy with ha|ha
  · exact h _ (mem_filter.mp ha).1
  obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  obtain ⟨hi,hj⟩ := mem_filter.mp ha
  obtain ⟨hi',hj'⟩ := mem_filter.mp hb
  rw [expand hf hj hj']
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (neg_pos.mpr hj').le (h _ hi))
    (mul_nonpos_of_nonneg_of_nonpos hj.le (h _ hi'))

theorem obey (hf : Form f) (h : x ∈ cut f s) : f x ≤ 0 := by
  rcases mem_union.mp h with ha|ha
  · exact (mem_filter.mp ha).2
  obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  rw [expand hf (mem_filter.mp ha).2 (mem_filter.mp hb).2]
  exact le_of_eq (by ring)

theorem size (s : Finset (J → ℕ)) (f : (J → ℕ) → ℤ) :
    (cut f s).card ≤ s.card + s.card*s.card := by
  unfold cut
  refine (card_union_le _ _).trans (Nat.add_le_add (card_filter_le _ _) (card_image_le.trans ?_))
  rw [card_product]
  exact Nat.mul_le_mul (card_filter_le _ _) (card_filter_le _ _)

end
end Frontier.Rays
