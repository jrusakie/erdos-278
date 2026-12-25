import Frontier.Bags.Separate
import Frontier.Bags.Code

/-! A five-cycle split at two non-neighbours. On the shared
rows the full meeting graph, even together with every subset density,
does not suffice for a legal join. -/
namespace Frontier.Bags.Cycle
open Finset Six Peel
open scoped Classical
noncomputable section

def n : Fin 5 → ℕ := ![154,442,266,286,646]
def short : Finset (Fin 5) := {0,1,2}
def long : Finset (Fin 5) := {0,4,3,2}
def boundary : Finset (Fin 5) := {0,2}
def x : Fin 5 → ℕ := ![0,3,4,7,9]
def y : Fin 5 → ℕ := ![0,3,5,6,9]

theorem positive : ∀ i, 0 < n i := by decide
theorem distinct : Function.Injective n := by
  intro i j
  exact (by decide : ∀ i j, n i = n j → i=j) i j

theorem clear_left : Clear n short x := by unfold Clear Meets Nat.ModEq; decide
theorem clear_right : Clear n long y := by unfold Clear Meets Nat.ModEq; decide

theorem same :
    short ∩ long = boundary ∧
    (∀ i ∈ boundary, ∀ j ∈ boundary, Meets n x i j ↔ Meets n y i j) ∧
    (∀ S ⊆ boundary, fraction n x S = fraction n y S) ∧
    ∀ d, 2 ∣ d → ¬ Equal d boundary x y := by
  have he : short ∩ long = boundary := by decide
  refine ⟨he,by unfold Meets Nat.ModEq; decide,?_,?_⟩
  · intro S h
    rw [← he] at h
    have hu : Clear n S x := fun i hi j hj => clear_left i (mem_inter.mp (h hi)).1
      j (mem_inter.mp (h hj)).1
    have hv : Clear n S y := fun i hi j hj => clear_right i (mem_inter.mp (h hi)).2
      j (mem_inter.mp (h hj)).2
    exact ((bound_clear positive _ _).2.mpr hu).trans ((bound_clear positive _ _).2.mpr hv).symm
  intro d hd h
  have ht := (h 0 (by decide) 2 (by decide) 2 hd hd).mp
    (by decide : x 0 ≡ x 2 [MOD 2])
  exact (by decide : ¬ y 0 ≡ y 2 [MOD 2]) ht

theorem different (a b : Fin 5 → ℕ)
    (ha : fraction n a short = ∑ i ∈ short, 1/(n i:ℝ))
    (hb : fraction n b long = ∑ i ∈ long, 1/(n i:ℝ)) :
    a 0 % 2 = a 2 % 2 ∧ b 0 % 2 ≠ b 2 % 2 := by
  have hu := (bound_clear positive short a).2.mp ha
  have hv := (bound_clear positive long b).2.mp hb
  have h₁ : a 0 % 2 ≠ a 1 % 2 := hu 0 (by decide) 1 (by decide) (by decide)
  have h₂ : a 1 % 2 ≠ a 2 % 2 := hu 1 (by decide) 2 (by decide) (by decide)
  have h₃ : b 0 % 2 ≠ b 4 % 2 := hv 0 (by decide) 4 (by decide) (by decide)
  have h₄ : b 4 % 2 ≠ b 3 % 2 := hv 4 (by decide) 3 (by decide) (by decide)
  have h₅ : b 3 % 2 ≠ b 2 % 2 := hv 3 (by decide) 2 (by decide) (by decide)
  omega

end
end Frontier.Bags.Cycle
