import Frontier.Orbit.Recover

/-! The two-profile equivalence is an orbit relation. Every permutation
in the group acts on attainable profiles and lifts to row labels. -/
namespace Frontier.Orbit
open Finset Relabel Menu
open scoped Classical
noncomputable section
variable {d : ℕ} {u v : Vector} {f : ℕ → ℕ}

theorem Motion.lt (h : Motion d f) {i : ℕ} (hi : i < d) : f i < d :=
  mem_range.mp (h.perm.mapsTo (mem_range.mpr hi))

theorem Motion.equivalent (h : Motion d f) (he : ∀ x < d, u (f x) = v x) : Equivalent d v u := by
  refine ⟨f,⟨⟨?_,?_,?_⟩,?_⟩,fun x hx => he _ (Relabel.lt hx),?_⟩
  · intro x hx
    have hl := Relabel.lt hx
    exact mem_filter.mpr ⟨mem_range.mpr (h.lt hl),(he x hl).symm ▸ (mem_filter.mp hx).2⟩
  · intro x hx y hy he
    exact h.perm.injOn (mem_filter.mp hx).1 (mem_filter.mp hy).1 he
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := h.perm.surjOn (mem_filter.mp hy).1
    exact ⟨x,mem_filter.mpr ⟨hx,(he x (mem_range.mp hx)) ▸ (mem_filter.mp hy).2⟩,rfl⟩
  · intro x hx y hy e hd
    exact (h.keep _ (Relabel.lt hx) _ (Relabel.lt hy) _ hd).mp
  intro x hx y hy e hd
  exact (h.keep _ (Relabel.lt hx) _ (Relabel.lt hy) _ hd).mpr

theorem motion_iff (hd : 0 < d) :
    Equivalent d v u ↔ ∃ f, Motion d f ∧ ∀ x < d, u (f x) = v x := by
  refine ⟨?_,?_⟩
  · rintro ⟨f,⟨hf,hh⟩,hm,hb⟩
    have hx : Same (fun _ => d) (live d v) id f := fun i hi j hj e h _ =>
      ⟨hh i hi j hj e h,hb i hi j hj e h⟩
    obtain ⟨g,hg,he⟩ := extend hd (fun _ _ => dvd_refl _) hx
    have ha (x) (hx : x ∈ live d v) : g x = f x :=
      ((he x hx x (Relabel.lt hx)).mp (Nat.ModEq.refl _)).eq_of_lt_of_lt
        (hg.lt (Relabel.lt hx)) (Relabel.lt (hf.mapsTo hx))
    refine ⟨g,hg,fun x hx => ?_⟩
    by_cases hz : v x = 0
    · rw [hz]
      by_contra ht
      obtain ⟨y,hy,hy'⟩ := hf.surjOn (mem_filter.mpr ⟨mem_range.mpr (hg.lt hx),ht⟩)
      have hr := hg.perm.injOn (mem_range.mpr (Relabel.lt hy)) (mem_range.mpr hx)
        ((ha _ hy).trans hy')
      exact (mem_filter.mp hy).2 (hr.symm ▸ hz)
    have hl : x ∈ live d v := mem_filter.mpr ⟨mem_range.mpr hx,hz⟩
    rw [ha x hl,hm x hl]
  rintro ⟨_,h,he⟩
  exact h.equivalent he

theorem lift {I : Type*} {n : I → ℕ} {s : Finset I}
    (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n s) (h : Motion d f) (a : I → ℕ) :
    ∃ b, ∀ x < d, profile n s d b x = profile n s d a (f x) := by
  have hp := Nat.pos_of_dvd_of_pos hd (span_pos hn s)
  obtain ⟨c,hc⟩ := split_at hn hd a
  have hh (i : I) : ∃ z, z < d ∧ f z = a i % d := by
    obtain ⟨z,hz,he⟩ := h.perm.surjOn (mem_range.mpr (Nat.mod_lt (a i) hp))
    exact ⟨z,mem_range.mp hz,he⟩
  choose b hb hb' using hh
  refine ⟨Cut.labels n s d b c,fun x hx => ?_⟩
  rw [Cut.cell hn hd _ _ hx,hc _ (h.lt hx)]
  have he : slice n s d b x = slice n s d a (f x) := by
    refine filter_congr fun i _ => ?_
    have ht := h.keep x hx (b i) (hb i) _ (Nat.gcd_dvd_right (n i) _)
    rw [hb'] at ht
    have hm := (Nat.mod_modEq (a i) d).of_dvd (Nat.gcd_dvd_right (n i) _)
    exact ⟨fun h₀ => (ht.mp h₀).trans hm,fun h₀ => ht.mpr (h₀.trans hm.symm)⟩
  rw [he]

end
end Frontier.Orbit
