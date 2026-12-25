import Frontier.Distinct.Panel
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic.Linarith

/-! No asymptotic approximation for the arithmetic comparison. Euler's
divergence theorem is used only to choose a finite preliminary grid. -/
namespace Frontier.Detection
open Finset Grid
open scoped Classical
noncomputable section

theorem batch (k B : ℕ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ k < p) ∧
      B * ∏ p ∈ s, (p-1) < ∏ p ∈ s, p := by
  let f (z : Nat.Primes) : ℝ := 1 / z.val
  have hf : 0 ≤ f := fun z => by unfold f; positivity
  have hex : ∃ t : Finset Nat.Primes, (B:ℝ) + (k+1:ℕ) < ∑ z ∈ t, f z := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le hf h)
  obtain ⟨t,ht⟩ := hex
  let a := t.image Subtype.val
  let s := a.filter (fun p => k < p)
  have hp (p : ℕ) (h : p ∈ a) : p.Prime := by
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    exact q.property
  have hs (p : ℕ) (h : p ∈ s) : p.Prime ∧ k < p :=
    ⟨hp p (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  refine ⟨s,hs,?_⟩
  have he : ∑ p ∈ a, (1:ℝ)/p = ∑ z ∈ t, f z := sum_image (fun _ _ _ _ h => Subtype.ext h)
  have hsmall : ∑ p ∈ a \ s, (1:ℝ)/p ≤ (k+1:ℕ) := by
    have hj : a \ s ⊆ range (k+1) := by
      intro p h
      rw [mem_range]
      obtain ⟨ha,hb⟩ := mem_sdiff.mp h
      exact Nat.lt_succ_iff.mpr (le_of_not_gt fun h' => hb (mem_filter.mpr ⟨ha,h'⟩))
    have hh := sum_le_card_nsmul (a \ s) (fun p => (1:ℝ)/p) 1 (fun p h => by
      have hh := (hp p (mem_sdiff.mp h).1).one_lt
      exact div_le_self (by norm_num) (by exact_mod_cast hh.le))
    have hj' := (card_le_card hj).trans_eq (card_range _)
    simpa only [nsmul_eq_mul,mul_one] using hh.trans
      (show (a \ s).card • (1:ℝ) ≤ (k+1:ℕ) by simpa using
        (show ((a \ s).card : ℝ) ≤ (k+1:ℕ) by exact_mod_cast hj'))
  have hlarge : (B:ℝ) < ∑ p ∈ s, (1:ℝ)/p := by
    rw [← he, ← sum_sdiff (filter_subset (fun p => k < p) a)] at ht
    change (B:ℝ) + (k+1:ℕ) < (∑ p ∈ a \ s, (1:ℝ)/p) + ∑ p ∈ s, (1:ℝ)/p at ht
    linarith
  have hi (z : Finset ℕ) (hz : z ⊆ s) :
      1 + ∑ p ∈ z, (1:ℝ)/p ≤ ∏ p ∈ z, (p:ℝ) / ↑(p-1) := by
    induction z using Finset.induction_on with
    | empty => simp
    | @insert p z h ih =>
      have hpr := (hs p (hz (mem_insert_self _ _))).1.one_lt
      have h₀ : 0 < (p:ℝ) := by positivity
      have h₁ : (1:ℝ) < (p:ℝ) := by exact_mod_cast hpr
      have h₂ : (1:ℝ)+1/p ≤ (p:ℝ) / ↑(p-1) := by
        rw [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
        rw [le_div_iff₀ (by linarith)]
        field_simp
        nlinarith
      rw [sum_insert h,prod_insert h]
      have hsum : 0 ≤ ∑ j ∈ z, (1:ℝ)/j := sum_nonneg (fun _ _ => by positivity)
      refine le_trans ?_ (mul_le_mul h₂ (ih (Subset.trans (subset_insert _ _) hz)) (by linarith)
        (by positivity))
      nlinarith [mul_nonneg (show 0 ≤ (1:ℝ)/p by positivity) hsum]
  have htot := lt_of_lt_of_le (hlarge.trans_le (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))) (hi s Subset.rfl)
  rw [prod_div_distrib] at htot
  have hpos : 0 < ∏ p ∈ s, (↑(p-1) : ℝ) :=
    prod_pos (fun p h => by exact_mod_cast Nat.sub_pos_of_lt (hs p h).1.one_lt)
  rw [← Nat.cast_lt (α := ℝ),Nat.cast_mul,Nat.cast_prod,Nat.cast_prod]
  exact (lt_div_iff₀ hpos).mp htot

end
end Frontier.Detection
