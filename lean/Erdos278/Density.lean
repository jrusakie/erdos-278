import Erdos278.Digits
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Natural density on a full period

We use genuine limits on the nonnegative integers. The remainder and its
contribution to the count are bounded by the period.
-/

noncomputable section
open scoped Classical
open Filter Topology Finset
namespace Erdos278

def countBelow (P : ℕ → Prop) (N : ℕ) : ℕ :=
  ((range N).filter P).card

def HasDensity (P : ℕ → Prop) (δ : ℝ) : Prop :=
  Tendsto (fun N : ℕ => (countBelow P N : ℝ) / N) atTop (𝓝 δ)

theorem count_period_add {P : ℕ → Prop} {L : ℕ} (h : ∀ x, P (L + x) ↔ P x) (m : ℕ) :
    countBelow P (L + m) = countBelow P L + countBelow P m := by
  unfold countBelow
  simp only [card_filter]
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  simp [h]

theorem count_periods {P : ℕ → Prop} {L : ℕ} (h : ∀ x, P (L + x) ↔ P x) (q r : ℕ) :
    countBelow P (L * q + r) = q * countBelow P L + countBelow P r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Nat.add_comm (L * q) L, Nat.add_assoc, count_period_add h,
        ih, Nat.succ_mul, ← Nat.add_assoc, Nat.add_comm (countBelow P L)]

theorem count_remainder {P : ℕ → Prop} {L : ℕ} (h : ∀ x, P (L + x) ↔ P x) (N : ℕ) :
    countBelow P N = (N / L) * countBelow P L + countBelow P (N % L) := by
  simpa only [Nat.div_add_mod] using count_periods h (N / L) (N % L)

theorem hasDensity_periodic {P : ℕ → Prop} {L : ℕ} (hL : 0 < L)
    (h : ∀ x, P (L + x) ↔ P x) :
    HasDensity P ((countBelow P L : ℝ) / L) := by
  have hc : Tendsto (fun N : ℕ => (countBelow P (N % L) : ℝ) / N) atTop (𝓝 0) := by
    refine tendsto_bdd_div_atTop_nhds_zero (b := 0) (B := (L : ℝ))
      (.of_forall fun _ => Nat.cast_nonneg _) (.of_forall fun n => ?_) tendsto_natCast_atTop_atTop
    apply Nat.cast_le.mpr
    exact (card_filter_le _ _).trans ((card_range _).le.trans (Nat.mod_lt _ hL).le)
  have he := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_mod_div_atTop_nhds_zero_nat hL)).mul_const ((countBelow P L : ℝ) / L)
  have hh := he.add hc
  rw [sub_zero, one_mul, add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with N hN
  rw [count_remainder h N, Nat.cast_add, Nat.cast_mul]
  have hL' := Nat.cast_ne_zero (R := ℝ) |>.mpr hL.ne'
  have hN' := Nat.cast_ne_zero (R := ℝ) |>.mpr hN
  have hq : (L : ℝ) * ((N / L : ℕ) : ℝ) + ((N % L : ℕ) : ℝ) = N := by
    exact_mod_cast Nat.div_add_mod N L
  field_simp
  rw [← hq]
  ring

theorem countBelow_eq_fintype (P : ℕ → Prop) (L : ℕ) :
    countBelow P L = Fintype.card {x : Fin L // P x.val} := by
  rw [Fintype.card_subtype]
  unfold countBelow
  rw [card_filter, card_filter]
  exact (Fin.sum_univ_eq_sum_range (fun n => if P n then 1 else 0) L).symm

end Erdos278
