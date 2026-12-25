import Frontier.Backtrack.Turn

/-! The first request uses only numbers. Any decomposition of the
scaled record works with any realization of its right component. -/
namespace Frontier.Backtrack
open Finset Rays
open scoped Classical
noncomputable section
variable {p q d e : ℕ} {u v z f : Vector} {I : Type*} {n a b : I → ℕ} {s t : Finset I}
open Menu
variable {L R : Finset Vector} [DecidableEq I] {l r : Plan I}

def origins (p q d : ℕ) (L R : Finset Vector) (z : Vector) :=
  R.filter (fun v => ∃ u ∈ grid (p.gcd (q.lcm d)) L,
    scale (multiplier p q d L) z = combine p q d u v)

def ask (p q d : ℕ) (L R : Finset Vector) (z : Vector) : Vector :=
  pick (origins p q d L R z) (fun _ => 0)

theorem origin (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : d ∣ spanOf n (s ∪ t))
    (hl : Basis (Frontier.transfer n s t d) (universeOf n s (Frontier.transfer n s t d)) L)
    (hr : Basis (Frontier.transfer n t s d) (universeOf n t (Frontier.transfer n t s d)) R)
    (hz : z ∈ fuse (spanOf n s) (spanOf n t) d L R) :
    ask (spanOf n s) (spanOf n t) d L R z ∈ R ∧
    ∃ u ∈ grid (Frontier.transfer n s t d) L, scale (multiplier (spanOf n s) (spanOf n t) d L) z =
      combine (spanOf n s) (spanOf n t) d u (ask (spanOf n s) (spanOf n t) d L R z) := by
  let S := thin d (raw (spanOf n s) (spanOf n t) d L R)
  have he := deletion (Nat.pos_of_dvd_of_pos hd (span_pos hn _))
    (raw (spanOf n s) (spanOf n t) d L R)
  have hs : scale (multiplier (spanOf n s) (spanOf n t) d L) z ∈ (↑S : Set Vector) := by
    unfold S
    rw [(integral hn hst hd hl hr he).1]
    exact ⟨z,hz,rfl⟩
  obtain ⟨x,hx,v,hv,h⟩ := mem_raw.mp (he.1 hs)
  have ho : (origins (spanOf n s) (spanOf n t) d L R z).Nonempty :=
    ⟨v,mem_filter.mpr ⟨hv,x,hx,h⟩⟩
  exact mem_filter.mp (picked ho _)

theorem respond (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : d ∣ spanOf n (s ∪ t))
    (hl : Basis (Frontier.transfer n s t d) (universeOf n s (Frontier.transfer n s t d)) L)
    (hr : Basis (Frontier.transfer n t s d) (universeOf n t (Frontier.transfer n t s d)) R)
    (hz : z ∈ fuse (spanOf n s) (spanOf n t) d L R)
    (hb : profile n t (Frontier.transfer n t s d) b =
      ask (spanOf n s) (spanOf n t) d L R z) :
    ∃ x ∈ L, ∃ b', Moved n t ((spanOf n t).lcm d) (Frontier.transfer n s t d) b b' ∧
      ∃ f, Orbit.Motion d f ∧ ∀ j < d,
        combine (spanOf n s) (spanOf n t) d x (profile n t (Frontier.transfer n t s d) b') (f j) = z j := by
  have he := deletion (Nat.pos_of_dvd_of_pos hd (span_pos hn _))
    (raw (spanOf n s) (spanOf n t) d L R)
  have hs : scale (multiplier (spanOf n s) (spanOf n t) d L) z ∈
      (↑(thin d (raw (spanOf n s) (spanOf n t) d L R)) : Set Vector) := by
    rw [(integral hn hst hd hl hr he).1]
    exact ⟨z,hz,rfl⟩
  obtain ⟨_,u,hu,hh⟩ := origin hn hst hd hl hr hz
  obtain ⟨_,⟨x,hx,b',hm,rfl⟩,hw⟩ := find_pair hn hst hd hl hr he hs hu hh b hb
  obtain ⟨f,hf,hg⟩ := (Orbit.motion_iff (Nat.pos_of_dvd_of_pos hd (span_pos hn _))).mp hw
  exact ⟨x,hx,b',hm,f,hf,fun j hj => Nat.eq_of_mul_eq_mul_left (denom_pos _ _) (hg j hj)⟩

end
end Frontier.Backtrack
