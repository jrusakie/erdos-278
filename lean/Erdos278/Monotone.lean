import Erdos278.Span
import Mathlib.Data.Set.Card

/-!
# Monotonicity under inclusion of intersection graphs

The alphabets, supports and number of words are arbitrary. A cylinder
prescribes just one letter at each coordinate of its support.
-/

open scoped Classical
open Submodule

namespace Erdos278
variable {I J : Type*} {D : J → Type*}
local notation "Ω" => Word D

def covered (S : I → Finset J) (a : I → Ω) : Set (Ω) :=
  {z | ∃ i, z ∈ cylinder (S i) (a i)}

def preserves (S : I → Finset J) (a b : I → Ω) : Prop :=
  ∀ i k, (cylinder (S i) (a i) ∩ cylinder (S k) (a k)).Nonempty →
    (cylinder (S i) (b i) ∩ cylinder (S k) (b k)).Nonempty

/-- All the cylinders containing x at the left end have a common point
at the right end. Indeed, their prescribed letters agree pairwise. -/
theorem simultaneous {S : I → Finset J} {a b : I → Ω} (h : preserves S a b) :
    ∃ B : Ω → Ω, ∀ i x, x ∈ cylinder (S i) (a i) → B x ∈ cylinder (S i) (b i) := by
  let relevant (x : Ω) (j : J) (i : I) := x ∈ cylinder (S i) (a i) ∧ j ∈ S i
  let B : Ω → Ω := fun x j =>
    if h' : ∃ i, relevant x j i then b h'.choose j else x j
  refine ⟨B, ?_⟩
  intro i x hx j hj
  have he : ∃ k, relevant x j k := ⟨i, hx, hj⟩
  have hk := he.choose_spec
  obtain ⟨z, hzk, hzi⟩ := h he.choose i ⟨x, hk.1, hx⟩
  dsimp only [B]
  rw [dite_eq_left he]
  exact (hzk j hk.2).symm.trans (hzi j hj)

variable [Fintype J] [∀ j, Fintype (D j)]

/-- With the same coordinate supports, deleting intersections between
pairs of cylinders cannot decrease the size of their union. -/
theorem union_mono_of_pairs {S : I → Finset J} {a b : I → Ω}
    (h : preserves S a b) :
    (covered S b).ncard ≤ (covered S a).ncard := by
  obtain ⟨B, hB⟩ := simultaneous h
  have hh (y : covered S b) : ∃ i, y.val ∈ cylinder (S i) (b i) := y.property
  choose i hi using hh
  let L : covered S b → Ω := fun y => a (i y)
  let u : covered S b → (Ω → ℚ) := fun y => row (L y) y.val
  let v : covered S a → (Ω → ℚ) := fun x => row x.val (B x.val)
  have hu : LinearIndependent ℚ u :=
    independent_right (D := D) L (fun y : covered S b => y.val) Subtype.val_injective
  have hc : Fintype.card (covered S b) ≤ Fintype.card (covered S a) := by
    apply card_le_of_independent_in_span u v hu
    intro y
    have hcyl : L y ∈ cylinder (S (i y)) (a (i y)) := fun _ _ => rfl
    have hmem := transfer_row B (hB (i y)) hcyl (hi y)
    apply (Submodule.span_mono _ : _ ≤ span ℚ (Set.range v)) hmem
    rintro _ ⟨t, rfl⟩
    exact ⟨⟨t.val, i y, t.property⟩, rfl⟩
  simpa only [Set.fintypeCard_eq_ncard] using hc

/-- The traditional minimum, when all prescriptions agree. -/
theorem aligned_minimum (S : I → Finset J) (a : I → Ω) (z : Ω) :
    (covered S (fun _ => z)).ncard ≤ (covered S a).ncard := by
  apply union_mono_of_pairs
  intro i k _
  exact ⟨z, fun _ _ => rfl, fun _ _ => rfl⟩

end Erdos278
