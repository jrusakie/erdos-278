import Frontier.Maximum
import Frontier.Observe
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Frontier.Align

/-! Completing the equal-residue theorem with an explicit inclusion-exclusion sum. -/
namespace Frontier
open Finset CongruenceCovering
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I]

def zeros (n : I → ℕ) (i : I) := (range (period n)).filter fun x => x % n i = 0

theorem zeros_count (n : I → ℕ) :
    count n 0 = (univ.biUnion (zeros n)).card := by
  unfold count tally
  congr 1
  ext x
  rw [mem_filter, mem_biUnion]
  have h (i : I) : (x : ℤ) ≡ 0 [ZMOD n i] ↔ x % n i = 0 := by
    simpa [Nat.ModEq] using (Int.natCast_modEq_iff (a := x) (b := 0) (n := n i))
  simp [Covered, h, zeros]

theorem sub_dvd (n : I → ℕ) (s : Finset I) : spanOf n s ∣ period n :=
  lcm_dvd fun i _ => dvd_lcm (mem_univ i)

theorem aligned_intersection {n : I → ℕ} (hn : ∀ i, 0 < n i) (s : Finset I)
    (hs : s.Nonempty) :
    (s.inf' hs (zeros n)).card = period n / spanOf n s := by
  have he : s.inf' hs (zeros n) =
      (range (period n)).filter fun x => x % spanOf n s = 0 := by
    ext x
    rw [mem_inf', mem_filter]
    have hh : (∀ i ∈ s, x % n i = 0) ↔ x % spanOf n s = 0 := by
      simpa only [Nat.ModEq, Nat.zero_mod] using
        (agree_lcm (n := n) (s := s) (x := x) (y := 0))
    rw [← hh]
    constructor
    · intro h
      obtain ⟨i,hi⟩ := hs
      exact ⟨(mem_filter.mp (h i hi)).1, fun j hj => (mem_filter.mp (h j hj)).2⟩
    · rintro ⟨hx, h⟩ i hi
      exact mem_filter.mpr ⟨hx, h i hi⟩
  rw [he, card_filter]
  exact constant_project (sub_dvd n s) (span_pos hn s)

theorem aligned_formula {n : I → ℕ} (hn : ∀ i, 0 < n i) :
    dens n 0 = ∑ s ∈ (univ : Finset I).powerset.filter (·.Nonempty),
      (-1 : ℝ) ^ (s.card + 1) / ((s.lcm n : ℕ) : ℝ) := by
  let D := (univ : Finset I).powerset.filter (·.Nonempty)
  have he : (count n 0 : ℤ) =
      ∑ s ∈ D, (-1 : ℤ) ^ (s.card + 1) * (↑(period n / spanOf n s) : ℤ) := by
    rw [zeros_count, inclusion_exclusion_card_biUnion, ← sum_coe_sort D]
    apply sum_congr rfl
    intro s _
    rw [aligned_intersection hn]
  have he' := congrArg (Int.cast : ℤ → ℝ) he
  simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one] at he'
  rw [dens, he', div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro s _
  have hp : (period n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (span_pos hn univ).ne'
  have hs : (spanOf n s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (span_pos hn s).ne'
  have hh : (↑(period n / spanOf n s) : ℝ) * (spanOf n s : ℝ) = period n := by
    exact_mod_cast Nat.div_mul_cancel (sub_dvd n s)
  change (-1 : ℝ) ^ (s.card + 1) * ↑(period n / spanOf n s) * (period n : ℝ)⁻¹ =
    (-1 : ℝ) ^ (s.card + 1) / (spanOf n s : ℝ)
  rw [← div_eq_mul_inv, div_eq_div_iff hp hs]
  rw [mul_assoc, hh]

end
end Frontier

namespace Erdos278
open CongruenceCovering
variable {ι : Type*} [Fintype ι]

-- Statement from Formal Conjectures, Apache 2.0. See NOTICE.
theorem erdos_278_min (n : ι → ℕ) (hn : ∀ i, 0 < n i) :
    ∃ δ : (ι → ℤ) → ℝ,
      (∀ a, HasNatDensity {x : ℕ | Covered n a x} (δ a)) ∧
      (∀ a, δ 0 ≤ δ a) ∧
      (∀ c : ℤ, δ (fun _ => c) = δ 0) ∧
      δ 0 = ∑ t ∈ (Finset.univ : Finset ι).powerset.filter (·.Nonempty),
        (-1 : ℝ) ^ (t.card + 1) / ((t.lcm n : ℕ) : ℝ) := by
  refine ⟨Frontier.dens n, Frontier.limits hn, ?_, ?_, Frontier.aligned_formula hn⟩
  · exact fun a => Frontier.common_le hn a 0
  · exact fun c => le_antisymm (Frontier.common_le hn 0 c) (Frontier.common_le hn _ 0)

end Erdos278
