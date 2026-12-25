import Frontier.Cuts.Precision
import Mathlib.Algebra.Order.Floor.Ring

/-! No oracle for assignments is needed to read the cut size.
Every optimal assignment also gives an optimal bipartition. -/
namespace Frontier.Cuts
open Finset Six Compact Peel
open scoped Classical
noncomputable section

variable {r N B : ℕ} {F : Fin r → Fin r → Prop} {n a b : Fin r → ℕ}
variable {i j k : Fin r} {e : Fin r × Fin r}

theorem Model.down (h : Model F n N B) (a : Fin r → ℕ) :
    (uncut F a:ℝ) < score n N (fraction n a univ) + 1 := by
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr h.pos
  have hu : (uncut F a:ℝ)*(2*(B:ℝ)+2*r) < (N:ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right (2*B+2*r) (uncut_le F a)).trans_lt h.large
  have hl := sum_le_sum (s:=pending F a) (fun e he => (h.precision he).2)
  rw [sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← mul_sum] at hl
  have hc := mul_le_mul_of_nonneg_left (h.bounds a).1 (pow_pos hp 3).le
  have hd := mul_le_mul_of_nonneg_left (h.improve a) (pow_pos hp 3).le
  change ((uncut F a:ℝ) * (2*(N:ℝ))) ≤ _ + (uncut F a:ℝ)*_ at hl
  apply lt_of_mul_lt_mul_left _ hp.le
  unfold score
  linarith only [hu,hl,hc,hd]

theorem Model.round (h : Model F n N B) {ρ : ℝ} (ha : fraction n a univ = ρ)
    (hu : ∀ b : Fin r → ℕ, fraction n b univ ≤ ρ) :
    IsLeast (Set.range (uncut F)) ⌈score n N ρ⌉₊ ∧ uncut F a = ⌈score n N ρ⌉₊ := by
  have hlo : uncut F a ≤ ⌈score n N ρ⌉₊ := by
    have hh := h.down a
    rw [ha] at hh
    have ht : (uncut F a:ℝ) < ((⌈score n N ρ⌉₊ + 1 : ℕ):ℝ) := by
      push_cast
      exact hh.trans_le (add_le_add (Nat.le_ceil _) le_rfl)
    exact Nat.le_of_lt_succ (Nat.cast_lt.mp ht)
  have hhi (b) : ⌈score n N ρ⌉₊ ≤ uncut F b := by
    apply Nat.ceil_le.mpr
    refine le_trans ?_ (h.up b)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hu (paint b)) _) (by positivity)
  have he := le_antisymm hlo (hhi a)
  refine ⟨⟨⟨_,he⟩,?_⟩,he⟩
  rintro _ ⟨b,rfl⟩
  exact hhi b

open Filter CongruenceCovering

theorem Model.answer (h : Model F n N B) {ρ : ℝ}
    (hu : IsGreatest {δ : ℝ | ∃ b : Fin r → ℤ, HasNatDensity {x : ℕ | Covered n b x} δ} ρ) :
    IsLeast (Set.range (uncut F)) ⌈score n N ρ⌉₊ ∧
    ∀ a : Fin r → ℤ, HasNatDensity {x : ℕ | Covered n a x} ρ →
      uncut F (reduce n a) = ⌈score n N ρ⌉₊ := by
  have hh (b) : fraction n b univ ≤ ρ := hu.2 ⟨_,actual h.live b⟩
  obtain ⟨b,hb⟩ := hu.1
  refine ⟨(h.round (tendsto_nhds_unique (Six.reduced h.live b) hb) hh).1,?_⟩
  exact fun a ha => (h.round (tendsto_nhds_unique (Six.reduced h.live a) ha) hh).2

end
end Frontier.Cuts
