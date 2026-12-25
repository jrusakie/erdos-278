/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
-- Adapted 2026-12-24. Only the two definitions below are reproduced.
-- The utility import, module syntax and category annotations are omitted.
import Frontier.Correct
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CongruenceCovering

open Filter Topology

variable {ι : Type*} [Fintype ι]

/-- `x` is covered by the system of congruences `x ≡ a i (mod n i)`. -/
def Covered (n : ι → ℕ) (a : ι → ℤ) (x : ℤ) : Prop := ∃ i, x ≡ a i [ZMOD n i]

open Classical in
/-- A set `s ⊆ ℕ` has natural density `δ`. -/
def HasNatDensity (s : Set ℕ) (δ : ℝ) : Prop :=
  Tendsto (fun N : ℕ => (((Finset.range N).filter (· ∈ s)).card : ℝ) / N) atTop (𝓝 δ)

end CongruenceCovering

/-! Limits and the elementary complement identity. The block argument adapts
J. Rusakiewicz, erdos-278, cb4b2f8, Density.lean. No import of that project. -/
namespace Frontier
open Filter Topology Finset CongruenceCovering
open scoped Classical
noncomputable section

def tally (P : ℕ → Prop) (N : ℕ) := ((range N).filter P).card

theorem tally_blocks {P : ℕ → Prop} {L : ℕ} (h : ∀ x, P (L + x) ↔ P x) (q r : ℕ) :
    tally P (L * q + r) = q * tally P L + tally P r := by
  have add (m : ℕ) : tally P (L + m) = tally P L + tally P m := by
    unfold tally
    simp only [card_filter]
    rw [sum_range_add]
    congr 1
    apply sum_congr rfl
    intro i _
    exact if_congr (h i) rfl rfl
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Nat.add_comm (L * q) L, Nat.add_assoc, add,
        ih, Nat.succ_mul, ← Nat.add_assoc, Nat.add_comm (tally P L)]

theorem periodic_limit {P : ℕ → Prop} {L : ℕ} (hL : 0 < L)
    (h : ∀ x, P (L + x) ↔ P x) :
    HasNatDensity {x | P x} ((tally P L : ℝ) / L) := by
  have hc : Tendsto (fun N : ℕ => (tally P (N % L) : ℝ) / N) atTop (𝓝 0) := by
    refine tendsto_bdd_div_atTop_nhds_zero (b := 0) (B := (L : ℝ))
      (.of_forall fun _ => Nat.cast_nonneg _) (.of_forall fun n => ?_) tendsto_natCast_atTop_atTop
    apply Nat.cast_le.mpr
    exact (card_filter_le _ _).trans ((card_range _).le.trans (Nat.mod_lt _ hL).le)
  have he := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_mod_div_atTop_nhds_zero_nat hL)).mul_const ((tally P L : ℝ) / L)
  have hh := he.add hc
  rw [sub_zero, one_mul, add_zero] at hh
  change Tendsto (fun N : ℕ => (tally P N : ℝ) / N) atTop _
  apply hh.congr'
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with N hN
  have hr : tally P N = (N / L) * tally P L + tally P (N % L) := by
    simpa only [Nat.div_add_mod] using tally_blocks h (N / L) (N % L)
  rw [hr, Nat.cast_add, Nat.cast_mul]
  have hL' := Nat.cast_ne_zero (R := ℝ) |>.mpr hL.ne'
  have hN' := Nat.cast_ne_zero (R := ℝ) |>.mpr hN
  have hq : (L : ℝ) * ((N / L : ℕ) : ℝ) + ((N % L : ℕ) : ℝ) = N := by
    exact_mod_cast Nat.div_add_mod N L
  field_simp
  rw [← hq]
  ring

variable {I : Type*} [Fintype I]

def period (n : I → ℕ) := spanOf n univ
def count (n : I → ℕ) (a : I → ℤ) := tally (fun x : ℕ => Covered n a x) (period n)
def dens (n : I → ℕ) (a : I → ℤ) : ℝ := (count n a : ℝ) / period n

theorem limits {n : I → ℕ} (hn : ∀ i, 0 < n i) (a : I → ℤ) :
    HasNatDensity {x : ℕ | Covered n a x} (dens n a) := by
  apply periodic_limit (span_pos hn univ)
  intro x
  unfold Covered
  apply exists_congr
  intro i
  have hd : (n i : ℤ) ∣ (spanOf n univ : ℤ) := by
    exact_mod_cast (show n i ∣ spanOf n univ from dvd_lcm (mem_univ i))
  have he : ((spanOf n univ + x : ℕ) : ℤ) ≡ x [ZMOD n i] := by
    rw [Nat.cast_add, Int.add_modEq_right_iff]
    exact hd
  exact ⟨fun h => he.symm.trans h, fun h => he.trans h⟩

/-- Canonical representatives, including for negative input integers. -/
def reduce (n : I → ℕ) (a : I → ℤ) (i : I) := (a i % (n i : ℤ)).toNat

theorem reduce_iff {n : I → ℕ} (hn : ∀ i, 0 < n i) (a : I → ℤ) (x : ℕ) :
    ¬ Covered n a x ↔ avoids n univ (reduce n a) x := by
  have he (i : I) : (x : ℤ) ≡ a i [ZMOD n i] ↔ x % n i = reduce n a i % n i := by
    change _ ↔ x ≡ reduce n a i [MOD n i]
    rw [← Int.natCast_modEq_iff, reduce, Int.toNat_of_nonneg
      (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (hn i).ne'))]
    simp only [Int.ModEq, Int.emod_emod]
  simp [Covered, avoids, he]

theorem tally_complement {n : I → ℕ} {a : I → ℤ} {b : I → ℕ}
    (h : ∀ x : ℕ, ¬ Covered n a x ↔ avoids n univ b x) :
    count n a + profile n univ 1 b 0 = period n := by
  rw [scalar_count]
  have he : (∑ x ∈ range (spanOf n univ), free n univ b x) =
      ((range (period n)).filter fun x : ℕ => ¬ Covered n a x).card := by
    rw [card_filter]
    apply sum_congr rfl
    intro x _
    unfold free
    exact if_congr (h x).symm rfl rfl
  rw [he]
  exact (card_filter_add_card_filter_not (s := range (period n))
    (fun x : ℕ => Covered n a x)).trans (card_range _)

theorem lift_complement (n : I → ℕ) (a : I → ℕ) :
    count n (fun i => (a i : ℤ)) + profile n univ 1 a 0 = period n := by
  apply tally_complement
  intro x
  simp [Covered, avoids, Int.natCast_modEq_iff, Nat.ModEq]

end
end Frontier
