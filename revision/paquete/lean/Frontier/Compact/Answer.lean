import Frontier.Compact.Search

/-! Second explicit answer, proved by its own upper and lower bounds. -/
namespace Frontier.Compact
open CongruenceCovering Finset Filter
variable {I : Type*} [Fintype I] [LinearOrder I] {n : I → ℕ}

noncomputable def ratio (n : I → ℕ) : ℝ := (numerator n : ℝ) / period n

theorem sparse_realizes (hn : ∀ i, 0 < n i) :
    HasNatDensity {x : ℕ | Covered n (fun i => (sparse n i : ℤ)) x} (ratio n) := by
  rw [ratio,← sparse_count hn]
  exact limits hn _

theorem sparse_greatest (hn : ∀ i, 0 < n i) :
    IsGreatest {δ : ℝ | ∃ a : I → ℤ, HasNatDensity {x : ℕ | Covered n a x} δ} (ratio n) := by
  refine ⟨⟨_,sparse_realizes hn⟩,?_⟩
  rintro δ ⟨a,ha⟩
  rw [← tendsto_nhds_unique (limits hn a) ha]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (sparse_bound hn _)) (Nat.cast_nonneg _)

theorem sparse_equal (hn : ∀ i, 0 < n i) {T : Plan I} (ht : T.Valid) (hT : T.rows = univ) :
    ratio n = value n T := by
  rw [ratio,sparse_agrees hn ht hT,value]

end Frontier.Compact

namespace Erdos278
open CongruenceCovering Frontier Frontier.Compact Finset

def short_residues (A : Finset ℕ) : ↥A → ℕ := sparse (fun i : ↥A => i.val)
def covered_in_period (A : Finset ℕ) : ℕ := numerator (fun i : ↥A => i.val)

theorem sparse_maximum (A : Finset ℕ) (hA : ∀ p ∈ A, 0 < p) :
    IsGreatest {δ : ℝ | ∃ a : ↥A → ℤ,
      HasNatDensity {x : ℕ | Covered (fun i : ↥A => i.val) a x} δ}
      ((covered_in_period A : ℝ) / period (fun i : ↥A => i.val)) :=
  sparse_greatest (n := fun i : ↥A => i.val) fun i => hA i.val i.property

theorem sparse_formula (A : Finset ℕ) (hA : ∀ p ∈ A, 0 < p) :
    (covered_in_period A : ℝ) / period (fun i : ↥A => i.val) =
      erdos_278.parts.i.answer A :=
  sparse_equal (n := fun i : ↥A => i.val) (fun i => hA i.val i.property)
    (canonical_valid A) (canonical_rows A)

theorem sparse_witness (A : Finset ℕ) (hA : ∀ p ∈ A, 0 < p) :
    let n := fun i : ↥A => i.val
    (∀ i, short_residues A i < cap n univ i) ∧
    Cheap (apart n univ (short_residues A)) (short_residues A) ∧
    HasNatDensity {x : ℕ | Covered n (fun i => (short_residues A i : ℤ)) x}
      (erdos_278.parts.i.answer A) := by
  let n := fun i : ↥A => i.val
  have hn : ∀ i, 0 < n i := fun i => hA i.val i.property
  obtain ⟨hc,hd⟩ := (is_small _ _).mp (output_small hn)
  refine ⟨hc,hd,?_⟩
  rw [← sparse_formula A hA]
  exact sparse_realizes hn

end Erdos278
