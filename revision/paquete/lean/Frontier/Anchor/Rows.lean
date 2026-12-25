import Frontier.Anchor.Product

/-! Unary rows in disjoint coordinates, plus any number of rows
using the full shared period. The last rows have common low word zero. -/
namespace Frontier.Anchor
open Finset Orbit
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
variable {D : Finset ℕ} {G : ℕ → Finset I}
variable {H : Finset I}

def faces (n : I → ℕ) (s H : Finset I) (d : ℕ) (a : I → ℕ) (q x : ℕ) :=
  ∏ i ∈ (s \ H).filter (fun i => low n d i = q), letter n d a x i

def plain (r : I → ℕ) (H : Finset I) := ∏ i ∈ H, r i
def marked (r : I → ℕ) (H : Finset I) := ∏ i ∈ H, (r i-1)

structure Shape (n : I → ℕ) (s : Finset I) (d : ℕ) (D : Finset ℕ) (H : Finset I) : Prop where
  base : Base D
  total : d = ∏ q ∈ D, q
  subset : H ⊆ s
  full : ∀ i ∈ H, low n d i = d
  short : ∀ i ∈ s \ H, low n d i ∈ D

theorem unary (h : Shape n s d D H) (a : I → ℕ) (x : ℕ) :
    (∏ i ∈ s \ H, letter n d a x i) = ∏ q ∈ D, faces n s H d a q (x % q) := by
  rw [← prod_fiberwise_of_maps_to h.short]
  apply prod_congr rfl
  intro q _
  apply prod_congr rfl
  intro i hi
  simp only [letter,Nat.ModEq,(mem_filter.mp hi).2,Nat.mod_mod]

theorem long (h : Shape n s d D H) (ha : ∀ i ∈ H, a i = 0) {x : ℕ} (hx : x < d) :
    (∏ i ∈ H, letter n d a x i) =
      if x = 0 then marked (rest n d) H else plain (rest n d) H := by
  split
  · rename_i he
    apply prod_congr rfl
    intro i hi
    simp [letter,h.full i hi,ha i hi,he,Nat.ModEq]
  rename_i he
  apply prod_congr rfl
  intro i hi
  simp [letter,h.full i hi,ha i hi,Nat.ModEq,Nat.mod_eq_of_lt hx,he]

theorem correction (hp : Private n s d) (h : Shape n s d D H) (ha : ∀ i ∈ H, a i = 0)
    {x : ℕ} (hx : x < d) :
    profile n s d a x +
      (if x = 0 then (∏ q ∈ D, faces n s H d a q 0) *
        (plain (rest n d) H - marked (rest n d) H) else 0) =
      (∏ q ∈ D, faces n s H d a q (x % q)) * plain (rest n d) H := by
  have he : profile n s d a x = ∏ i ∈ s, letter n d a x i := factors hp a hx
  rw [he,← prod_sdiff h.subset,unary h,long h ha hx]
  have hm : marked (rest n d) H ≤ plain (rest n d) H :=
    prod_le_prod fun i _ => Nat.sub_le _ _
  split
  · subst x
    simp only [Nat.zero_mod,← mul_add,Nat.add_sub_of_le hm]
  simp

end
end Frontier.Anchor
