import Frontier.Peel.Score
import Frontier.Maximum

/-! An additional answer to both the value and witness requests, with
a uniform bound on the number of placements scored. -/
namespace Frontier.Peel
open Finset Filter CongruenceCovering
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {n : I → ℕ}

def density (n : I → ℕ) := (covered n : ℝ) / period n

theorem attained (hn : ∀ i, 0 < n i) :
    HasNatDensity {x : ℕ | Covered n (fun i => (labels n i : ℤ)) x} (density n) := by
  rw [density,← exact_count hn]
  exact limits hn _

theorem greatest (hn : ∀ i, 0 < n i) :
    IsGreatest {δ : ℝ | ∃ a : I → ℤ, HasNatDensity {x : ℕ | Covered n a x} δ}
      (density n) := by
  refine ⟨⟨_,attained hn⟩,?_⟩
  rintro δ ⟨a,ha⟩
  rw [← tendsto_nhds_unique (limits hn a) ha]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (universal hn _)) (Nat.cast_nonneg _)

end
end Frontier.Peel

namespace Erdos278
open Frontier Finset CongruenceCovering
open scoped Classical
noncomputable section

def column_value (A : Finset ℕ) := Peel.density (fun i : ↥A => i.val)

def column_residues (A : Finset ℕ) := fun i : ↥A => (Peel.labels (fun j : ↥A => j.val) i : ℤ)

theorem column_maximum (A : Finset ℕ) (hA : ∀ p ∈ A, 0 < p) :
    IsGreatest {δ : ℝ | ∃ a : ↥A → ℤ,
      HasNatDensity {x : ℕ | Covered (fun i : ↥A => i.val) a x} δ} (column_value A) :=
  Peel.greatest (n:=fun i : ↥A => i.val) fun i => hA i.val i.property

theorem column_witness (A : Finset ℕ) (hA : ∀ p ∈ A, 0 < p) :
    (∀ i : ↥A, 0 ≤ column_residues A i ∧ column_residues A i < i.val) ∧
    HasNatDensity {x : ℕ | Covered (fun i : ↥A => i.val) (column_residues A) x}
      (column_value A) := by
  have hn : ∀ i : ↥A, 0 < i.val := fun i => hA i.val i.property
  exact ⟨fun i => ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (Peel.reduced hn i)⟩,Peel.attained hn⟩

theorem column_agrees (A : Finset ℕ) (hA : ∀ p ∈ A, 0 < p) :
    column_value A = erdos_278.parts.i.answer A :=
  (column_maximum _ hA).unique (erdos_278.parts.i _ hA)

theorem column_bound (A : Finset ℕ) :
    let r := A.card
    let B := Peel.capBits r
    B^2 ≤ 2304*(r^3*(Nat.log 2 r+1)) ∧
      (Peel.trials (fun i : ↥A => i.val)).length ≤ 2^B := by
  have h := Peel.trials_bound (fun i : ↥A => i.val)
  rw [Fintype.card_coe] at h
  exact ⟨Peel.square_bound _,h⟩

end
end Erdos278
