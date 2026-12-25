import Frontier.Forcing.Rivals

/-! States keep a distinguished side A fixed and add all new factors
to its complement. The threshold X may be chosen arbitrarily large. -/
namespace Frontier.Forcing
open Finset Barrier
open scoped Classical
noncomputable section

structure Extended (c : Finset ℕ) (X : ℕ) (s : Finset ℕ) : Prop where
  incl : c ⊆ s
  indep : Independent s
  new : ∀ p ∈ s \ c, p.Prime ∧ X < p

structure Stage (c a : Finset ℕ) (X : ℕ) (s : Finset ℕ) : Prop extends Extended c X s where
  subset : a ⊆ s
  pos : 0 < g s a
  start : (X:ℝ) * g s a < 1
  room : ∀ p ∈ s, (p:ℝ) * g s a < 1

variable {c s a : Finset ℕ} {X q : ℕ}

theorem Extended.add (h : Extended c X s) (hq : q.Prime) (hl : X < q)
    (ht : ∀ p ∈ s, p < q) : Extended c X (insert q s) := by
  have hh (p : ℕ) (hp : p ∈ s) : q.Coprime p :=
    hq.coprime_iff_not_dvd.mpr (fun hm => (ht p hp).not_ge
      (Nat.le_of_dvd (lt_trans (by decide) (h.indep.large p hp)) hm))
  refine ⟨h.incl.trans (subset_insert _ _),⟨?_,?_⟩,?_⟩
  · intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · exact hq.one_lt
    · exact h.indep.large p hp
  · intro p hp r hr hn
    rcases mem_insert.mp hp with rfl|hps <;> rcases mem_insert.mp hr with rfl|hrs
    · exact (hn rfl).elim
    · exact hh _ hrs
    · exact (hh _ hps).symm
    · exact h.indep.sep p hps r hrs hn
  · intro p hp
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    rcases mem_insert.mp hp with rfl|hp
    · exact ⟨hq,hl⟩
    · exact h.new p (mem_sdiff.mpr ⟨hp,hn⟩)

structure Move (s a : Finset ℕ) (q : ℕ) : Prop where
  prime : q.Prime
  left : 1 < (q:ℝ) * g s a
  right : (q:ℝ) * g s a < 2
  half : g s a < 2*w q
  below : w q < g s a

theorem Move.later (h : Stage c a X s) (hm : Move s a q) (p : ℕ) (hp : p ∈ s) : p < q := by
  have he := lt_of_mul_lt_mul_right ((h.room p hp).trans hm.left) h.pos.le
  exact_mod_cast he

theorem Move.fresh (h : Stage c a X s) (hm : Move s a q) : q ∉ s :=
  fun hq => lt_irrefl _ (hm.later h q hq)

theorem Move.down (h : Stage c a X s) (hm : Move s a q) :
    g (insert q s) a = g s a - w q :=
  shift (hm.fresh h) h.subset 1

theorem Move.next (h : Stage c a X s) (hm : Move s a q) : Stage c a X (insert q s) := by
  have he : X < q := by
    exact_mod_cast lt_of_mul_lt_mul_right (h.start.trans hm.left) h.pos.le
  have hs : 0 < g (insert q s) a := by rw [hm.down h]; linarith [hm.below]
  have hl : (q:ℝ) * g (insert q s) a < 1 := by
    have hh := mul_le_mul_of_nonneg_left hm.half.le (Nat.cast_nonneg (α := ℝ) q)
    rw [hm.down h]
    linarith [hm.right]
  have ht (p : ℕ) (hp : p < q) : (p:ℝ) * g (insert q s) a < 1 :=
    (mul_lt_mul_of_pos_right (by exact_mod_cast hp : (p:ℝ) < q) hs).trans hl
  refine ⟨h.toExtended.add hm.prime he (hm.later h),h.subset.trans (subset_insert _ _),
    hs,ht X he,fun p hp => ?_⟩
  rcases mem_insert.mp hp with rfl|hp
  · exact hl
  · exact ht p (hm.later h p hp)

end
end Frontier.Forcing
