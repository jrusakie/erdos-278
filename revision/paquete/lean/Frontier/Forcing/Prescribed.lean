import Frontier.Forcing.Interval
import Frontier.Forcing.Descent

/-! Any unordered partition can be prescribed by a nonempty finite set
of prime factors above any threshold. In every optimal extension all the
new rows are marked on the same side. -/
namespace Frontier.Forcing
open Finset Barrier
open scoped Classical
noncomputable section

variable {c s a : Finset ℕ} {X q : ℕ}

theorem ceiling_window (c : Finset ℕ) (M : ℕ) :
    ∃ X ≥ M, Window X ∧ ∀ p ∈ c, p ≤ X := by
  obtain ⟨R,hR,hh⟩ := prime_between
  let X := max ⌈R⌉₊ (max M (c.sup id))
  have hr : R ≤ (X:ℝ) := (Nat.le_ceil R).trans
    (by exact_mod_cast (show ⌈R⌉₊ ≤ X from le_max_left _ _))
  have hm : M ≤ X := (le_max_left _ _).trans (le_max_right _ _)
  have hc : c.sup id ≤ X := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨X,hm,⟨by exact_mod_cast hR.trans hr,fun x hx => hh x (hr.trans hx)⟩,?_⟩
  exact fun _ hp => (le_sup (f := id) hp).trans hc

theorem prescribed (hi : Independent c) (hc : c.Nonempty) (ha : a ⊆ c) (M : ℕ) :
    ∃ s d : Finset ℕ,
      Extended c M s ∧ (s \ c).Nonempty ∧ (∀ p ∈ s \ c, ∀ i ∈ c, i < p) ∧
      (d = a ∨ d = c \ a) ∧ (∀ x, Best s x ↔ cut s x 0 = d ∨ cut s x 1 = d) := by
  obtain ⟨X,hM,hX,hb⟩ := ceiling_window c M
  have hh : ∃ d, (d = a ∨ d = c \ a) ∧ d ⊆ c ∧ 0 < g c d := by
    rcases (nonzero hi hc ha).lt_or_gt with hl|hl
    · refine ⟨c \ a,.inr rfl,sdiff_subset,?_⟩
      rw [show g c (c \ a) = -g c a from (flip ha 1).2]
      exact neg_pos.mpr hl
    · exact ⟨a,.inl rfl,ha,hl⟩
  obtain ⟨d,hd,hc',hg⟩ := hh
  obtain ⟨s,h,hn,ho⟩ := finalize hi hc hc' hg hX hb
  exact ⟨s,d,⟨h.incl,h.indep,fun p hp => ⟨(h.new p hp).1,hM.trans_lt (h.new p hp).2⟩⟩,
    hn,fun p hp i hi => (hb i hi).trans_lt (h.new p hp).2,hd,ho⟩

theorem restrict_independent (hi : Independent s) (h : a ⊆ s) : Independent a :=
  ⟨fun i hi' => hi.large i (h hi'),fun i hi' j hj => hi.sep i (h hi') j (h hj)⟩

theorem Extended.frame (h : Extended c X s) (hc : c.Nonempty) (ht : (s \ c).Nonempty) :
    (spanOf row c).gcd (spanOf row (s \ c)) = 2 ∧
    Set.InjOn row (↑(s \ c)) ∧ ∀ p ∈ s \ c, ¬ row p ∣ spanOf row c := by
  have hg (p : ℕ) (hp : p ∈ s \ c) : (spanOf row c).gcd (row p) = 2 :=
    overlap (restrict_independent h.indep
      (insert_subset (mem_sdiff.mp hp).1 h.incl)) hc (mem_sdiff.mp hp).2
  have hm : (spanOf row (∅ ∪ (s \ c))).gcd (spanOf row c) ∣ 2 := by
    apply gcd_union_cap pos (by simp)
    exact fun p hp => dvd_of_eq ((Nat.gcd_comm _ _).trans (hg p hp))
  rw [empty_union,Nat.gcd_comm] at hm
  refine ⟨Nat.dvd_antisymm hm (Nat.dvd_gcd (even_period hc) (even_period ht)),?_,?_⟩
  · intro p hp q hq he
    rw [twice (h.indep.large p (mem_sdiff.mp hp).1),
      twice (h.indep.large q (mem_sdiff.mp hq).1)] at he
    omega
  · intro p hp hd
    have hh := hg p hp
    have hl := h.indep.large p (mem_sdiff.mp hp).1
    rw [Nat.gcd_eq_right hd,twice hl] at hh
    omega

end
end Frontier.Forcing
