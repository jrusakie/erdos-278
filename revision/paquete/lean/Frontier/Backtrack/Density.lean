import Frontier.Backtrack.Optimal

/-! A second tree formula with minimum universal menus, proved
directly against every integer labeling in the original problem. -/
namespace Erdos278
open Finset Filter CongruenceCovering Frontier
open scoped Classical
noncomputable section

def ray_holes (A : Finset ℕ) := Backtrack.cost (fun i : ↥A => i.val) (canonical A)

def ray_answer (A : Finset ℕ) : ℝ :=
  let m := period (fun i : ↥A => i.val)
  ((m - ray_holes A : ℕ) : ℝ) / m

def ray_residues (A : Finset ℕ) := fun i : ↥A =>
  ((Backtrack.witness (fun i : ↥A => i.val) (canonical A) i % i.val : ℕ) : ℤ)

theorem ray_certificate (A : Finset ℕ) (hA : ∀ i ∈ A, 0 < i) :
    let n := fun i : ↥A => i.val
    count n (ray_residues A) = period n - ray_holes A ∧
    ∀ a : ↥A → ℤ, count n a ≤ period n - ray_holes A := by
  let n := fun i : ↥A => i.val
  let w := Backtrack.witness n (canonical A)
  have hn : ∀ i, 0 < n i := fun i => hA i.val i.property
  obtain ⟨hl,hu⟩ := Backtrack.optimal hn (canonical_valid A)
  rw [canonical_rows] at hl hu
  constructor
  · have hh := lift_complement n (fun i => w i % n i)
    have hm : profile n univ 1 (fun i => w i % n i) = profile n univ 1 w :=
      Backtrack.same (fun _ _ => Nat.mod_modEq _ _) _
    rw [hm,hl] at hh
    exact Nat.eq_sub_of_add_eq hh
  intro a
  change count n a ≤ period n - Backtrack.cost n (canonical A)
  have hm := tally_complement (reduce_iff hn a)
  have hh := hu (reduce n a)
  omega

theorem ray_witness (A : Finset ℕ) (hA : ∀ i ∈ A, 0 < i) :
    HasNatDensity {x : ℕ | Covered (fun i : ↥A => i.val) (ray_residues A) x} (ray_answer A) := by
  have hn : ∀ i : ↥A, 0 < i.val := fun i => hA i.val i.property
  unfold ray_answer
  dsimp only
  rw [← (ray_certificate A hA).1]
  exact limits hn _

theorem ray_maximum (A : Finset ℕ) (hA : ∀ i ∈ A, 0 < i) :
    IsGreatest {δ : ℝ | ∃ a : ↥A → ℤ,
      HasNatDensity {x : ℕ | Covered (fun i : ↥A => i.val) a x} δ} (ray_answer A) := by
  have hn : ∀ i : ↥A, 0 < i.val := fun i => hA i.val i.property
  refine ⟨⟨ray_residues A,ray_witness A hA⟩,?_⟩
  rintro δ ⟨a,ha⟩
  rw [← tendsto_nhds_unique (limits hn a) ha]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((ray_certificate A hA).2 a))
    (Nat.cast_nonneg _)

theorem ray_agrees (A : Finset ℕ) (hA : ∀ i ∈ A, 0 < i) :
    ray_answer A = erdos_278.parts.i.answer A := by
  have hn : ∀ i : ↥A, 0 < i.val := fun i => hA i.val i.property
  rw [ray_answer,ray_holes,Backtrack.crosscheck hn (canonical_valid A)]
  rfl

end
end Erdos278
