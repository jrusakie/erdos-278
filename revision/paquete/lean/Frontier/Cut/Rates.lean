import Frontier.Cut.Slice

/-! Marginal costs of omitting rows. The averaging bound charges the
ceiling of B/(n_i-1) for each absent row when B is positive. -/
namespace Frontier.Cut
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [DecidableEq I] {n a : I → ℕ} {s t : Finset I} {d A B K : ℕ}

def Rates (n : I → ℕ) (t : Finset I) (B : ℕ) (w : I → ℕ) :=
  ∀ s ⊆ t, ∀ c, B + ∑ i ∈ t \ s, w i ≤ gap n t s c

theorem averaging {k m v r : ℕ} (hr : 0 < r)
    (hk : k = 0 ∨ (k-1)*(r-1) < B) (h : r * (B + m) ≤ (r-1)*v) :
    B + (k+m) ≤ v := by
  have hc : (r-1)*(B+m)+ B+m ≤ (r-1)*v := by
    rw [Nat.sub_mul,one_mul]
    have := Nat.mul_le_mul_right (B+m) (show 1 ≤ r from hr)
    rw [one_mul] at this
    omega
  by_contra! hlt
  rcases hk with rfl|hk
  · have := Nat.mul_le_mul_left (r-1) (show v ≤ B+m from by omega)
    omega
  · have hv : v ≤ B+m+(k-1) := by omega
    have hl := Nat.mul_le_mul_left (r-1) hv
    rw [Nat.mul_add _ (B+m), mul_comm _ (k-1)] at hl
    omega

omit [DecidableEq I] in
theorem seen (n : I → ℕ) (t s : Finset I) (c : I → ℕ) :
    observe n s (spanOf n t) (fun _ => 1) c = gap n t s c := by
  rw [gap,card_filter]; rfl

theorem average_rates (hn : ∀ i, 0 < n i) (hm : MinimumHoles n t B) {w : I → ℕ}
    (hw : ∀ i ∈ t, w i = 0 ∨ (w i - 1) * (n i - 1) < B) : Rates n t B w := by
  have general (u : Finset I) :
      ∀ s ⊆ t, t \ s = u → ∀ c, B + ∑ i ∈ u, w i ≤ gap n t s c := by
    induction u using Finset.induction_on with
    | empty =>
      intro s hs he c
      have hh : t = s := Subset.antisymm (sdiff_eq_empty_iff_subset.mp he) hs
      subst s
      rw [sum_empty,add_zero]
      exact hm.1 _
    | @insert i u hi ih =>
      intro s hs he c
      have hp : i ∈ t \ s := he.symm ▸ mem_insert_self _ _
      obtain ⟨hit,his⟩ := mem_sdiff.mp hp
      have hh : t \ insert i s = u := by
        have h' : (t \ s).erase i = u := by rw [he,erase_insert hi]
        rw [← h']
        ext j
        simp [and_left_comm]
      rw [sum_insert hi]
      apply averaging (hn i) (hw i hit)
      have hl := ih (insert i s) (insert_subset hit hs) hh
      rw [← seen,← sum_observe his _ (hn _)]
      have hsum : ∑ _ ∈ range (n i), (B + ∑ j ∈ u, w j) = n i * (B + ∑ j ∈ u, w j) := by
        rw [sum_const,card_range,smul_eq_mul]
      rw [← hsum]
      apply sum_le_sum
      intro r _
      rw [seen]
      exact hl _
  exact fun s hs => general _ s hs rfl

def fee (B r : ℕ) := if B = 0 then 0 else (B-1)/(r-1)+1

theorem fees (hn : ∀ i, 0 < n i) (hm : MinimumHoles n t B) :
    Rates n t B (fun i => fee B (n i)) := by
  refine average_rates hn hm (fun i _ => ?_)
  by_cases hb : B = 0
  · exact .inl (by simp [fee,hb])
  · right
    simp only [fee,ite_eq_right hb,Nat.add_sub_cancel]
    exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega)

theorem one_rate (hn : ∀ i, 0 < n i) (hm : MinimumHoles n t B) (hb : 0 < B) :
    Rates n t B (fun _ => 1) :=
  average_rates hn hm (fun _ _ => .inr (by simpa using hb))

end
end Frontier.Cut
