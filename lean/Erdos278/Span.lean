import Erdos278.Product

/-!
# The local span of a cylinder

For a fixed pair of cylinders with the same support, all rows whose two ends
belong to the respective cylinders lie in a space spanned by one atom for
each possible assignment of the free coordinates.
-/

noncomputable section

open scoped Classical
open Submodule
namespace Erdos278

variable {J : Type*} {D : J → Type*}
local notation "Ω" => Word D

def fixedProduct (S : Finset J) (a b z : Ω) : ℚ :=
  ↑(∏ j ∈ S, weight (a j) (b j) (z j))

def atom (S : Finset J) (a b : Ω) (w : cylinder S a) (z : Ω) : ℚ :=
  if w = fixAt S a z then fixedProduct S a b z else 0

variable [Fintype J]

def coeff (S : Finset J) (x y w : Ω) : ℚ :=
  ↑(∏ j ∈ Sᶜ, weight (x j) (y j) (w j))

theorem factor_row {S : Finset J} {a b x y : Ω}
    (hx : x ∈ cylinder S a) (hy : y ∈ cylinder S b) (z : Ω) :
    row x y z = coeff S x y (fixAt S a z) * fixedProduct S a b z := by
  have hc : coeff S x y (fixAt S a z) = coeff S x y z := by
    unfold coeff
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [fixAt_out S a z (Finset.mem_compl.mp hj)]
  have hs : fixedProduct S a b z = fixedProduct S x y z := by
    unfold fixedProduct
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [hx j hj, hy j hj]
  rw [hc, hs, mul_comm]
  unfold row productRow fixedProduct coeff
  rw [← Int.cast_mul, Finset.prod_mul_prod_compl]

variable [∀ j, Fintype (D j)]

theorem row_mem_atoms {S : Finset J} {a b x y : Ω}
    (hx : x ∈ cylinder S a) (hy : y ∈ cylinder S b) :
    row x y ∈ span ℚ (Set.range (atom S a b)) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun w => coeff S x y w, ?_⟩
  funext z
  rw [Finset.sum_apply, Finset.sum_eq_single (fixAt S a z)]
  · simp [atom, factor_row hx hy z]
  · intro w _ hw
    simp [atom, hw]
  · simp

/-- A common choice of right ends B(x) for all left cylinders lets us
transfer every row from one pair of cylinders into a global span. -/
theorem transfer_row {S : Finset J} {a b x y : Ω} (B : Ω → Ω)
    (hB : ∀ t ∈ cylinder S a, B t ∈ cylinder S b)
    (hx : x ∈ cylinder S a) (hy : y ∈ cylinder S b) :
    row x y ∈ span ℚ (Set.range (fun t : cylinder S a => row t (B t))) := by
  let u : cylinder S a → (Ω → ℚ) := fun t => row t.val (B t.val)
  have hu : LinearIndependent ℚ u :=
    independent_left (D := D) (fun t : cylinder S a => t.val)
      (fun t : cylinder S a => B t.val) Subtype.val_injective
  have he : span ℚ (Set.range u) = span ℚ (Set.range (atom S a b)) := by
    apply same_span_of_independent u (atom S a b) hu
    intro t
    exact row_mem_atoms (x := t.val) (y := B t.val) t.property (hB t.val t.property)
  change row x y ∈ span ℚ (Set.range u)
  rw [he]
  exact row_mem_atoms hx hy

end Erdos278
