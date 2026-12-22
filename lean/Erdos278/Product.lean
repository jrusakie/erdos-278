import Erdos278.Rank
import Mathlib.Data.Fintype.Pi

/-!
# An integral interpolation on a product

For two words a, b we take the product, over the coordinates j, of
3 times the unit vector at a j minus 2 times the unit vector at b j.
Reduction modulo 2 gives the unit vector at a, reduction modulo 3 the
one at b. In particular either distinct left or distinct right ends
certify linear independence over the rationals.
-/

noncomputable section

open scoped Classical
namespace Erdos278

def weight {D : Type*} (a b z : D) : ℤ :=
  (if a = z then 3 else 0) - (if b = z then 2 else 0)

@[simp] theorem weight_same {D : Type*} (a z : D) :
    weight a a z = if a = z then 1 else 0 := by
  by_cases h : a = z <;> simp [weight, h]

theorem reduce_two {D : Type*} (a b z : D) :
    (weight a b z : ZMod 2) = if a = z then 1 else 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have h3 : (3 : ZMod 2) = 1 := by decide
  by_cases h : a = z <;> by_cases k : b = z <;> simp [weight, h, k, h2, h3]

theorem reduce_three {D : Type*} (a b z : D) :
    (weight a b z : ZMod 3) = if b = z then 1 else 0 := by
  have h2 : (-2 : ZMod 3) = 1 := by decide
  have h3 : (3 : ZMod 3) = 0 := by decide
  by_cases h : a = z <;> by_cases k : b = z <;> simp [weight, h, k, h2, h3]

variable {J : Type*} {D : J → Type*}
abbrev Word {K : Type*} (B : K → Type*) := ∀ k, B k
local notation "Ω" => Word D

/-- A word with the coordinates of S prescribed. -/
def cylinder (S : Finset J) (a : Ω) : Set (Ω) := {x | ∀ j ∈ S, x j = a j}

/-- Reset the coordinates in S. -/
def fixAt (S : Finset J) (a z : Ω) : cylinder S a :=
  ⟨fun j => if j ∈ S then a j else z j, by
    intro j hj
    exact ite_eq_left hj⟩

@[simp] theorem fixAt_mem (S : Finset J) (a z : Ω) {j : J} (hj : j ∈ S) :
    (fixAt S a z).val j = a j := ite_eq_left hj

@[simp] theorem fixAt_out (S : Finset J) (a z : Ω) {j : J} (hj : j ∉ S) :
    (fixAt S a z).val j = z j := ite_eq_right hj

variable [Fintype J]

def productRow (a b z : Ω) : ℤ := ∏ j, weight (a j) (b j) (z j)

def row (a b z : Ω) : ℚ := productRow a b z

theorem product_delta {R : Type*} [CommRing R] (a z : Ω) :
    (∏ j, if a j = z j then (1 : R) else 0) = if a = z then 1 else 0 := by
  by_cases h : a = z
  · subst z
    simp
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

theorem productRow_two (a b z : Ω) :
    (productRow a b z : ZMod 2) = if a = z then 1 else 0 := by
  simp only [productRow, Int.cast_prod, reduce_two, product_delta]

theorem productRow_three (a b z : Ω) :
    (productRow a b z : ZMod 3) = if b = z then 1 else 0 := by
  simp only [productRow, Int.cast_prod, reduce_three, product_delta]

theorem independent_left {I : Type*} [Fintype I] (a b : I → Ω)
    (ha : Function.Injective a) : LinearIndependent ℚ (fun i => row (a i) (b i)) := by
  apply independent_of_identity_reduction (R := ZMod 2) a (fun i => productRow (a i) (b i))
  · intro i
    simp [productRow_two]
  · intro i k h
    simp [productRow_two, ha.ne h]

theorem independent_right {I : Type*} [Fintype I] (a b : I → Ω)
    (hb : Function.Injective b) : LinearIndependent ℚ (fun i => row (a i) (b i)) := by
  apply independent_of_identity_reduction (R := ZMod 3) b (fun i => productRow (a i) (b i))
  · intro i
    simp [productRow_three]
  · intro i k h
    simp [productRow_three, hb.ne h]

end Erdos278
