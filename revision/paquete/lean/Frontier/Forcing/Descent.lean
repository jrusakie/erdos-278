import Frontier.Forcing.Moves
import Frontier.Forcing.Prepare

/-! Minimize the number of strictly closer unordered partitions. If
positive, a tracked difference δ would fit n times under 2r for every n. -/
namespace Frontier.Forcing
open Finset Barrier
open scoped Classical
noncomputable section

variable {c s a b : Finset ℕ} {X k : ℕ}

theorem fit (hX : Window X) (hmin : ∀ t, Stage c a X t → k ≤ (rivals t a).card)
    (n : ℕ) (h : Stage c a X s) (hk : (rivals s a).card ≤ k) (hb : b ∈ rivals s a) :
    (n:ℝ) * (g s a - g s b) < 2 * g s a := by
  induction n generalizing s with
  | zero => rw [Nat.cast_zero,zero_mul]; linarith [h.pos]
  | succ n ih =>
    have hz : 0.62 * g s a < g s b := by
      by_contra! hz
      obtain ⟨q,hq,hw⟩ := large h hX
      have hl := eliminate h.subset (hq.fresh h) hw hb hz
      exact hl.not_ge (hk.trans (hmin _ (hq.next h)))
    obtain ⟨q,hq,hw⟩ := small h hX
    obtain ⟨hb',he⟩ := preserve h.subset (hq.fresh h) hw hb hz
    have hc := no_growth h.subset (hq.fresh h) hq.half
    have hd := ih (hq.next h) (hc.trans hk) hb'
    rw [he,hq.down h] at hd
    rw [Nat.cast_succ]
    linarith [hq.half,(rival.mp hb).2.1]

theorem first (hX : Window X) (h : ∃ t, Stage c a X t) :
    ∃ s, Stage c a X s ∧ rivals s a = ∅ := by
  have hex : ∃ k, ∃ t, Stage c a X t ∧ (rivals t a).card = k := by
    obtain ⟨t,ht⟩ := h
    exact ⟨_,t,ht,rfl⟩
  let k := Nat.find hex
  obtain ⟨s,hs,hk⟩ := Nat.find_spec hex
  have hmin (t) (ht : Stage c a X t) : k ≤ (rivals t a).card :=
    Nat.find_min' hex ⟨t,ht,rfl⟩
  refine ⟨s,hs,eq_empty_iff_forall_notMem.mpr ?_⟩
  intro b hb
  have hp := sub_pos.mpr (rival.mp hb).2.2
  obtain ⟨n,hn⟩ := exists_nat_gt (2*g s a / (g s a-g s b))
  exact (fit hX hmin n hs hk.le hb).not_ge ((div_lt_iff₀ hp).mp hn).le

theorem finalize (hi : Independent c) (hc : c.Nonempty) (ha : a ⊆ c) (hg : 0 < g c a)
    (hX : Window X) (hb : ∀ p ∈ c, p ≤ X) :
    ∃ s, Extended c X s ∧ (s \ c).Nonempty ∧
      ∀ x, Best s x ↔ cut s x 0 = a ∨ cut s x 1 = a := by
  obtain ⟨s,h,he⟩ := first hX (start hi hc ha hg hb)
  obtain ⟨q,hq,_⟩ := small h hX
  have ht := hq.next h
  have hq' : q ∉ c := fun hc => hq.fresh h (h.incl hc)
  have hc' : rivals (insert q s) a = ∅ := by
    have hh := no_growth h.subset (hq.fresh h) hq.half
    rw [he,card_empty] at hh
    exact card_eq_zero.mp (Nat.eq_zero_of_le_zero hh)
  exact ⟨_,ht.toExtended,⟨q,mem_sdiff.mpr ⟨mem_insert_self _ _,hq'⟩⟩,
    optimal_iff ht.indep (insert_nonempty _ _) ht.subset ht.pos hc'⟩

end
end Frontier.Forcing
