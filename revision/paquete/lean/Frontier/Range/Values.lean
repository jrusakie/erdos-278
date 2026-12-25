import Frontier.Scale.Bits
import Frontier.Abundant.Densities
import Frontier.Compact.Search

/-! All actual densities, not only the ones realized by minimal graphs. -/
namespace Frontier.Range
open Finset Filter CongruenceCovering
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {n a : I → ℕ} {k : ℕ} {δ : ℝ}

def counts (n : I → ℕ) :=
  (range (period n + 1)).filter fun k => ∃ a : I → ℕ, (clear n univ a).card = k

def densities (n : I → ℕ) := (counts n).image (Abundant.coveredValue n)

theorem mem_counts : k ∈ counts n ↔ ∃ a : I → ℕ, (clear n univ a).card = k := by
  refine ⟨fun h => (mem_filter.mp h).2,?_⟩
  rintro ⟨b,rfl⟩
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
    ((card_le_card (filter_subset _ _)).trans_eq (card_range _))),b,rfl⟩

theorem mem_densities (hn : ∀ i, 0 < n i) :
    δ ∈ densities n ↔ ∃ a : I → ℤ, HasNatDensity {x : ℕ | Covered n a x} δ := by
  constructor
  · intro h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    obtain ⟨b,rfl⟩ := mem_counts.mp hk
    have hh := Compact.total_area n univ b
    have he := Compact.count_volume hn b
    rw [Compact.measure hn] at he
    refine ⟨fun i => (b i : ℤ),?_⟩
    rw [Abundant.coveredValue,
      show period n - (clear n univ b).card = count n (fun i => (b i : ℤ)) by
        unfold period; omega]
    exact limits hn _
  · rintro ⟨a,ha⟩
    have hh := Compact.total_area n univ (reduce n a)
    refine mem_image.mpr ⟨_,mem_counts.mpr ⟨reduce n a,rfl⟩,?_⟩
    rw [← tendsto_nhds_unique (limits hn a) ha,Abundant.coveredValue,dens,Compact.count_area hn]
    rw [show period n - (clear n univ (reduce n a)).card = (Compact.area n univ (reduce n a)).card by
      unfold period; omega]

theorem minimal_sub (n : I → ℕ) : Abundant.densities n ⊆ densities n := by
  apply image_subset_image
  intro k hk
  obtain ⟨b,_,h⟩ := (mem_filter.mp hk).2
  exact mem_counts.mpr ⟨b,h⟩

theorem period_bound (hn : ∀ i, 0 < n i) : (counts n).card ≤ period n := by
  cases isEmpty_or_nonempty I with
  | inl h =>
    have he : counts n ⊆ {(clear n univ (fun _ => 0)).card} := by
      intro k hk
      obtain ⟨a,rfl⟩ := mem_counts.mp hk
      rw [show a = fun _ => 0 from funext (fun i => isEmptyElim i)]
      exact mem_singleton_self _
    apply (card_le_card he).trans
    rw [card_singleton]
    exact span_pos hn _
  | inr h =>
    obtain ⟨i⟩ := h
    suffices counts n ⊆ range (period n) from (card_le_card this).trans_eq (card_range _)
    intro k hk
    obtain ⟨a,rfl⟩ := mem_counts.mp hk
    have hp : 0 < period n := span_pos hn _
    have he : a i % period n ∈ Compact.area n univ a :=
      Compact.in_area.mpr ⟨Nat.mod_lt _ hp,i,mem_univ _,(Nat.mod_modEq _ _).of_dvd
        (show n i ∣ period n from dvd_lcm (mem_univ _))⟩
    have hh := card_pos.mpr (show (Compact.area n univ a).Nonempty from ⟨_,he⟩)
    have ht := Compact.total_area n univ a
    rw [mem_range,period]
    omega

end
end Frontier.Range
