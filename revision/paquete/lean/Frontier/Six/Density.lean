import Frontier.Six.Threshold
import Frontier.Compact.Search

/-! Natural densities, including arbitrary integer labels, for the
bottleneck certificate. -/
namespace Frontier.Six
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {m : ℕ} {n a b x y : I → ℕ}
variable {S T U V : Finset I} {i j u v : I} {B : Finset (Finset I)} {C : List (I → ℕ)}
open Filter CongruenceCovering
variable {D : ℕ}

theorem actual (hn : ∀ i, 0 < n i) (a : I → ℕ) :
    HasNatDensity {x : ℕ | Covered n (fun i => (a i : ℤ)) x} (Peel.fraction n a univ) := by
  simpa only [Covered,mem_univ,true_and] using Peel.sample_density hn a univ

theorem reduced (hn : ∀ i, 0 < n i) (a : I → ℤ) :
    HasNatDensity {x : ℕ | Covered n a x} (Peel.fraction n (reduce n a) univ) := by
  have hh := limits hn a
  rw [dens,Compact.count_area hn] at hh
  exact hh

theorem certificate (hn : ∀ i, 0 < n i) (h : inevitable n D) :
    (∀ a : I → ℤ, ∀ δ, HasNatDensity {x : ℕ | Covered n a x} δ → δ ≤ cap n D) ∧
    (IsGreatest {δ : ℝ | ∃ b : I → ℤ, HasNatDensity {x : ℕ | Covered n b x} δ} (cap n D) ↔
      ∃ i j, i ≠ j ∧ pair n i j = D ∧ hits n i j) ∧
    (∀ a : I → ℤ, HasNatDensity {x : ℕ | Covered n a x} (cap n D) ↔
      ∃ i j, i ≠ j ∧ pair n i j = D ∧ Only n (reduce n a) i j) := by
  have hu (a : I → ℤ) (δ : ℝ) (ha : HasNatDensity {x : ℕ | Covered n a x} δ) :
      δ ≤ cap n D := by
    rw [← tendsto_nhds_unique (reduced hn a) ha]
    exact (paid hn h _).1
  refine ⟨hu,⟨?_,?_⟩,?_⟩
  · intro hm
    obtain ⟨a,ha⟩ := hm.1
    exact (attainable hn h).mp ⟨_,tendsto_nhds_unique (reduced hn a) ha⟩
  · intro he
    obtain ⟨a,ha⟩ := (attainable hn h).mpr he
    refine ⟨⟨_,ha ▸ actual hn a⟩,?_⟩
    rintro δ ⟨b,hb⟩
    exact hu _ _ hb
  intro a
  rw [← (paid hn h (reduce n a)).2]
  exact ⟨fun ha => tendsto_nhds_unique (reduced hn a) ha,fun he => he ▸ reduced hn a⟩

end
end Frontier.Six
