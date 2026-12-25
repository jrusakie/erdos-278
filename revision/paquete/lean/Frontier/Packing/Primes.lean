import Frontier.Prices
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic.Linarith

/-! A finite batch of new primes in an interval of reciprocal sums.
The construction in this directory builds on Theorem 10.1 of Balister,
Bollobás, Morris, Sahasrabudhe and Tiba (arXiv:1811.03547). -/
namespace Frontier.Packing
open Finset
open scoped Classical
noncomputable section
def rate (s : Finset ℕ) : ℝ := ∑ m ∈ s, (1:ℝ)/m

theorem plenty (k : ℕ) (B : ℝ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ k < p) ∧ B < rate s := by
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
  exact hlarge

theorem window (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ k < p) ∧ b ≤ rate s ∧ rate s < 2*b := by
  obtain ⟨l,hl⟩ := exists_nat_gt (1/b)
  obtain ⟨s,hp,hs⟩ := plenty (k+l) b
  let T := s.powerset.filter fun t => b ≤ rate t
  have ht : T.Nonempty := ⟨s,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hs.le⟩⟩
  obtain ⟨t,ht,hm⟩ := exists_min_image T Finset.card ht
  obtain ⟨ht',hb'⟩ := mem_filter.mp ht
  have hsub := mem_powerset.mp ht'
  have hn : t.Nonempty := by
    by_contra! h
    simp [rate,h,not_le.mpr hb] at hb'
  obtain ⟨p,hpt⟩ := hn
  have hp' := hp p (hsub hpt)
  have he : rate (t.erase p) < b := by
    by_contra! he
    exact (card_erase_lt_of_mem hpt).not_ge
      (hm _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset p _).trans hsub),he⟩))
  have hg : (1:ℝ)/p < b := by
    have hu : (l:ℝ) < p := by exact_mod_cast (Nat.le_add_left _ _).trans_lt hp'.2
    exact (div_lt_iff₀ (by exact_mod_cast hp'.1.pos : 0 < (p:ℝ))).mpr
      (by rw [mul_comm]; exact (div_lt_iff₀ hb).mp (hl.trans hu))
  refine ⟨t,fun p h => ⟨(hp p (hsub h)).1,(Nat.le_add_right _ _).trans_lt (hp p (hsub h)).2⟩,
    hb',?_⟩
  have hr : rate (t.erase p) + (1:ℝ)/p = rate t := sum_erase_add _ _ hpt
  linarith

end
end Frontier.Packing
