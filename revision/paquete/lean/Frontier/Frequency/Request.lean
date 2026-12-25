import Frontier.Frequency.Tree

/-! Any right component of a surviving numerical record can be
requested first. The remaining requests use only standard replies. -/
namespace Frontier.Frequency
open Finset Menu Rays Tariff Separation
open scoped Classical
noncomputable section
variable {d e f p q D : ℕ} {u v z : Vector} {L R S : Finset Vector}
variable {I : Type*} {n a b : I → ℕ} {s t : Finset I}
def choices (p q d : ℕ) (L R : Finset Vector) (z : Vector) :=
  R.filter (fun v => ∃ u ∈ family (start p q d L),
    scale (start p q d L).1 z = combine p q d u v)

def request (p q d : ℕ) (L R : Finset Vector) (z : Vector) : Vector :=
  Backtrack.pick (choices p q d L R z) (fun _ => 0)

variable [DecidableEq I]

theorem stored (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : d ∣ spanOf n (s ∪ t))
    (hl : Basis (Frontier.transfer n s t d) (universeOf n s (Frontier.transfer n s t d)) L)
    (hr : Basis (Frontier.transfer n t s d) (universeOf n t (Frontier.transfer n t s d)) R)
    (hz : z ∈ blend (spanOf n s) (spanOf n t) d L R) :
    let A := start (spanOf n s) (spanOf n t) d L
    let V := thin d (stage (spanOf n s) (spanOf n t) d L R)
    let w := request (spanOf n s) (spanOf n t) d L R z
    scale A.1 z ∈ V ∧ w ∈ R ∧
      ∃ u ∈ family A, scale A.1 z = combine (spanOf n s) (spanOf n t) d u w := by
  let V := thin d (stage (spanOf n s) (spanOf n t) d L R)
  have he := deletion (Nat.pos_of_dvd_of_pos hd (span_pos hn _))
    (stage (spanOf n s) (spanOf n t) d L R)
  have hs : scale (start (spanOf n s) (spanOf n t) d L).1 z ∈ (↑V : Set Vector) := by
    unfold V
    rw [(integrity hn hst hd hl hr (prepared hn hl) he).1]
    exact ⟨z,hz,rfl⟩
  obtain ⟨x,hx,v,hv,h⟩ := mem.mp (he.1 hs)
  have ho : (choices (spanOf n s) (spanOf n t) d L R z).Nonempty :=
    ⟨v,mem_filter.mpr ⟨hv,x,hx,h⟩⟩
  exact ⟨hs,mem_filter.mp (Backtrack.picked ho _)⟩

theorem respond (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : d ∣ spanOf n (s ∪ t))
    (hl : Basis (Frontier.transfer n s t d) (universeOf n s (Frontier.transfer n s t d)) L)
    (hr : Basis (Frontier.transfer n t s d) (universeOf n t (Frontier.transfer n t s d)) R)
    (hz : z ∈ blend (spanOf n s) (spanOf n t) d L R)
    (hb : profile n t (Frontier.transfer n t s d) b =
      request (spanOf n s) (spanOf n t) d L R z) :
    ∃ x ∈ L, ∃ b', Moved n t ((spanOf n t).lcm d) (Frontier.transfer n s t d) b b' ∧
      ∃ g, Orbit.Motion d g ∧ ∀ j < d,
        combine (spanOf n s) (spanOf n t) d x (profile n t (Frontier.transfer n t s d) b') (g j) = z j := by
  have he := deletion (Nat.pos_of_dvd_of_pos hd (span_pos hn _))
    (stage (spanOf n s) (spanOf n t) d L R)
  obtain ⟨hx,_,u,hu,hh⟩ := stored hn hst hd hl hr hz
  rw [← hb] at hh
  have ha := prepared hn hl
  obtain ⟨_,⟨x,hx',b',hm,rfl⟩,hw⟩ := return_pair hn hst hd hl hr ha he hx hu hh
  obtain ⟨g,hg,hg'⟩ := (Orbit.motion_iff (Nat.pos_of_dvd_of_pos hd (span_pos hn _))).mp hw
  exact ⟨x,hx',b',hm,g,hg,fun j hj => Nat.eq_of_mul_eq_mul_left ha.1 (hg' j hj)⟩

end
end Frontier.Frequency
