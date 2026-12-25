import Frontier.Frequency.Optimal

/-! A bounded list at every numerical join, with reconstruction proved
directly against every integer labeling in the original problem. -/
namespace Erdos278
open Finset Filter CongruenceCovering Frontier
open scoped Classical
noncomputable section

def frequency_holes (A : Finset ℕ) := Frequency.cost (fun i : ↥A => i.val) (canonical A)

def frequency_answer (A : Finset ℕ) : ℝ :=
  let m := period (fun i : ↥A => i.val)
  ((m - frequency_holes A : ℕ) : ℝ) / m

def frequency_residues (A : Finset ℕ) := fun i : ↥A =>
  ((Frequency.witness (fun i : ↥A => i.val) (canonical A) i % i.val : ℕ) : ℤ)

theorem frequency_certificate (A : Finset ℕ) (hA : ∀ i ∈ A, 0 < i) :
    let n := fun i : ↥A => i.val
    count n (frequency_residues A) = period n - frequency_holes A ∧
    ∀ a : ↥A → ℤ, count n a ≤ period n - frequency_holes A := by
  let n := fun i : ↥A => i.val
  let w := Frequency.witness n (canonical A)
  have hn : ∀ i, 0 < n i := fun i => hA i.val i.property
  obtain ⟨hl,hu⟩ := Frequency.optimal hn (canonical_valid A)
  rw [canonical_rows] at hl hu
  constructor
  · have hh := lift_complement n (fun i => w i % n i)
    have hm : profile n univ 1 (fun i => w i % n i) = profile n univ 1 w :=
      Backtrack.same (fun _ _ => Nat.mod_modEq _ _) _
    rw [hm,hl] at hh
    exact Nat.eq_sub_of_add_eq hh
  intro a
  change count n a ≤ period n - Frequency.cost n (canonical A)
  have hm := tally_complement (reduce_iff hn a)
  have hh := hu (reduce n a)
  omega

theorem frequency_witness (A : Finset ℕ) (hA : ∀ i ∈ A, 0 < i) :
    HasNatDensity {x : ℕ | Covered (fun i : ↥A => i.val) (frequency_residues A) x} (frequency_answer A) := by
  have hn : ∀ i : ↥A, 0 < i.val := fun i => hA i.val i.property
  unfold frequency_answer
  dsimp only
  rw [← (frequency_certificate A hA).1]
  exact limits hn _

theorem frequency_maximum (A : Finset ℕ) (hA : ∀ i ∈ A, 0 < i) :
    IsGreatest {δ : ℝ | ∃ a : ↥A → ℤ,
      HasNatDensity {x : ℕ | Covered (fun i : ↥A => i.val) a x} δ} (frequency_answer A) := by
  have hn : ∀ i : ↥A, 0 < i.val := fun i => hA i.val i.property
  refine ⟨⟨frequency_residues A,frequency_witness A hA⟩,?_⟩
  rintro δ ⟨a,ha⟩
  rw [← tendsto_nhds_unique (limits hn a) ha]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((frequency_certificate A hA).2 a))
    (Nat.cast_nonneg _)

theorem frequency_agrees (A : Finset ℕ) (hA : ∀ i ∈ A, 0 < i) :
    frequency_answer A = erdos_278.parts.i.answer A := by
  have hn : ∀ i : ↥A, 0 < i.val := fun i => hA i.val i.property
  rw [frequency_answer,frequency_holes,Frequency.crosscheck hn (canonical_valid A)]
  rfl

end
end Erdos278
