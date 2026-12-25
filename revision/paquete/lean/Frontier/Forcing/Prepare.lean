import Frontier.Forcing.Stage
import Frontier.Distinct.Euler

/-! Consume primes in increasing order and stop just before crossing zero. -/
namespace Frontier.Forcing
open Finset Barrier Real
open scoped Classical
noncomputable section

variable {c s a t : Finset ℕ} {X q : ℕ}

theorem enough (hi : Independent c) (ha : a ⊆ c) (X : ℕ) :
    ∃ t : Finset ℕ, (∀ p ∈ t, p.Prime ∧ X < p) ∧ g c a < ∑ p ∈ t, w p := by
  obtain ⟨t,ht,he⟩ := Detection.batch X (part c (c \ a))
  have hi' : Independent t := ⟨fun p hp => (ht p hp).1.one_lt,fun p hp q hq hn =>
    (Nat.coprime_primes (ht p hp).1 (ht q hq).1).mpr hn⟩
  have hb : part c (c \ a) * part t t < part t (t \ t) := by
    have hh : part t t = ∏ p ∈ t, (p-1) := by
      exact prod_congr rfl fun p hp => ite_eq_left hp
    have hz : part t (t \ t) = ∏ p ∈ t, p := by
      exact prod_congr rfl fun p hp => ite_eq_right (by simp)
    rw [hh,hz]
    exact he
  have hx := Real.log_lt_log (mul_pos (part_pos hi (c \ a)) (part_pos hi' t))
    (show (part c (c \ a):ℝ)*part t t < part t (t \ t) by exact_mod_cast hb)
  rw [Real.log_mul (part_pos hi _).ne' (part_pos hi' _).ne'] at hx
  have hp : 0 ≤ log (part c a:ℝ) := by
    have h : 0 < part c a := Nat.cast_pos.mp (part_pos hi _)
    exact log_nonneg (by exact_mod_cast h)
  have heq : g t t = ∑ p ∈ t, w p := by simp [g,logGap,w]
  refine ⟨t,ht,?_⟩
  rw [← heq,g_eq hi ha,g_eq hi' (Subset.refl _)]
  linarith

theorem reach (h : Extended c X s) (hs : s.Nonempty) (ha : a ⊆ s)
    (hg : 0 < g s a) (ht : ∀ p ∈ t, p.Prime ∧ X < p ∧ ∀ j ∈ s, j < p)
    (hgt : g s a < ∑ p ∈ t, w p) :
    ∃ u, Stage c a X u := by
  induction t using Finset.strongInductionOn generalizing s with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with rfl|hn
    · rw [sum_empty] at hgt
      exact (hg.not_ge hgt.le).elim
    obtain ⟨q,hq,hmin⟩ := exists_min_image t id hn
    obtain ⟨hp,hX,hl⟩ := ht q hq
    have hq' : q ∉ s := fun h => lt_irrefl _ (hl _ h)
    have hnew := h.add hp hX hl
    have ha' := ha.trans (subset_insert q s)
    have he : g (insert q s) a = g s a - w q := shift hq' ha 1
    have hne := nonzero hnew.indep (insert_nonempty _ _) ha'
    rcases lt_or_gt_of_ne hne with hr|hr
    · have hsmall : g s a < 1 / ((q:ℝ)-1) :=
        lt_of_lt_of_le (by linarith) (price hp.one_lt).2
      have hh : 1 < (q:ℝ) := by exact_mod_cast hp.one_lt
      rw [lt_div_iff₀ (by linarith : 0 < (q:ℝ)-1)] at hsmall
      have hv (p : ℕ) (h : p < q) : (p:ℝ)*g s a < 1 := by
        have ht : (p:ℝ)+1 ≤ q := by exact_mod_cast h
        linarith [mul_le_mul_of_nonneg_right ht hg.le]
      exact ⟨s,h,ha,hg,hv X hX,fun p hp => hv p (hl p hp)⟩
    · apply ih (t.erase q) (erase_ssubset hq) hnew (insert_nonempty _ _) ha' hr
      · intro p h₁
        obtain ⟨hne,hpt⟩ := mem_erase.mp h₁
        obtain ⟨ha,hb,hc⟩ := ht p hpt
        refine ⟨ha,hb,fun j hj => ?_⟩
        rcases mem_insert.mp hj with rfl|hj
        · exact lt_of_le_of_ne (hmin p hpt) hne.symm
        · exact hc j hj
      · rw [← add_sum_erase t w hq] at hgt
        linarith

theorem start (hi : Independent c) (hc : c.Nonempty) (ha : a ⊆ c)
    (hg : 0 < g c a) (hX : ∀ p ∈ c, p ≤ X) :
    ∃ s, Stage c a X s := by
  obtain ⟨t,ht,hl⟩ := enough hi ha X
  have h : Extended c X c := ⟨Subset.refl _,hi,by simp⟩
  exact reach h hc ha hg (t := t) (fun p hp => ⟨(ht p hp).1,(ht p hp).2,
    fun j hj => (hX j hj).trans_lt (ht p hp).2⟩) hl

end
end Frontier.Forcing
