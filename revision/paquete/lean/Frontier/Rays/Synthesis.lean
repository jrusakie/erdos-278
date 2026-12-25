import Frontier.Rays.Integer

/-! Any irredundant reduction of the ray calculation gives a
minimum menu of unscaled, attainable profiles. One witness per
visited node suffices in the recovery pass. -/
namespace Frontier.Rays
open Finset
open scoped Classical
noncomputable section
open Separation Menu
variable {d e p q D : ℕ} {u v z : Vector} {U W : Set Vector} {L R : Finset Vector}
open Relax
variable {S : Finset Vector} {I : Type*} {n : I → ℕ} {s t : Finset I}

theorem output_size (hs : Basis d (↑(raw p q d L R)) S) :
    (output p q d L S).card ≤ budget (p.gcd (q.lcm d)) L.card * R.card :=
  card_image_le.trans ((card_le_card (show S ⊆ raw p q d L R from fun _ hx => hs.1 hx)).trans
    (finite p q d L R))

variable [DecidableEq I]

theorem basis (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : d ∣ spanOf n (s ∪ t))
    (hl : Basis (Frontier.transfer n s t d) (universeOf n s (Frontier.transfer n s t d)) L)
    (hr : Basis (Frontier.transfer n t s d) (universeOf n t (Frontier.transfer n t s d)) R)
    (hs : Basis d (↑(raw (spanOf n s) (spanOf n t) d L R)) S) :
    Basis d (universeOf n (s ∪ t) d) (output (spanOf n s) (spanOf n t) d L S) := by
  obtain ⟨he,hg⟩ := integral hn hst hd hl hr hs
  have hD : 0 < multiplier (spanOf n s) (spanOf n t) d L := denom_pos _ _
  refine ⟨hg,?_,reduced hD (by rw [← he]; exact hs.2.2)⟩
  intro u hu
  apply shrink hD
  rw [← he]
  exact (adequate hn hst hd hl hr _ (Set.mem_image_of_mem _ hu)).trans hs.2.1

theorem recovery (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : d ∣ spanOf n (s ∪ t))
    (hl : Basis (Frontier.transfer n s t d) (universeOf n s (Frontier.transfer n s t d)) L)
    (hr : Basis (Frontier.transfer n t s d) (universeOf n t (Frontier.transfer n t s d)) R)
    (hs : Basis d (↑(raw (spanOf n s) (spanOf n t) d L R)) S)
    (hz : z ∈ output (spanOf n s) (spanOf n t) d L S) :
    ∃ v ∈ R, ∀ b : I → ℕ, profile n t (Frontier.transfer n t s d) b = v →
      ∃ x ∈ L, ∃ b', Moved n t ((spanOf n t).lcm d) (Frontier.transfer n s t d) b b' ∧
        ∃ f, Orbit.Motion d f ∧ ∀ a : I → ℕ, profile n s (Frontier.transfer n s t d) a = x →
          ∀ j < d, profile n (s ∪ t) d (stitch s a b') (f j) = z j := by
  have hD : 0 < multiplier (spanOf n s) (spanOf n t) d L := denom_pos _ _
  have hx : scale (multiplier (spanOf n s) (spanOf n t) d L) z ∈ (↑S : Set Vector) := by
    rw [(integral hn hst hd hl hr hs).1]
    exact ⟨z,hz,rfl⟩
  obtain ⟨v,hv,hh⟩ := find hn hst hd hl hr hs hx
  refine ⟨v,hv,?_⟩
  intro b hb
  obtain ⟨_,⟨x,hx,b',hm,rfl⟩,hw⟩ := hh b hb
  obtain ⟨f,hf,hg⟩ := (Orbit.motion_iff (Nat.pos_of_dvd_of_pos hd (span_pos hn _))).mp hw
  refine ⟨x,hx,b',hm,f,hf,?_⟩
  intro a ha j hj
  rw [Relax.splice hn hst hd,ha]
  exact Nat.eq_of_mul_eq_mul_left hD (hg j hj)

end
end Frontier.Rays
