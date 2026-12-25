import Frontier.Backtrack.Reply
namespace Frontier.Backtrack
open Finset Rays
open scoped Classical
noncomputable section
variable {p q d e : ℕ} {u v z f : Vector} {I : Type*} {n a b : I → ℕ} {s t : Finset I}
open Menu
variable {L R : Finset Vector} [DecidableEq I] {l r : Plan I}

def finish (n : I → ℕ) (s : Finset I) (r : Plan I) (d : ℕ)
    (k : Reply) (a b : I → ℕ) :=
  turn (spanOf n (s ∪ r.rows)) d k.2.2 (stitch s a (redo n s r d b k.2.1))

theorem done (hn : ∀ i, 0 < n i) (hrt : r.Valid) (hst : Disjoint s r.rows)
    (hd : d ∣ spanOf n (s ∪ r.rows)) (ht : Relax.Trim d z)
    {k : Reply} (hk : Orbit.Motion d k.2.2) (hf : fits n s r d b z k)
    (ha : profile n s (Frontier.transfer n s r.rows d) a = k.1) :
    profile n (s ∪ r.rows) d (finish n s r d k a b) = z := by
  funext j
  by_cases hj : j < d
  · have he := hf j (mem_range.mpr hj)
    rw [replay_eq hn hrt (show Frontier.transfer n r.rows s d ∣ spanOf n r.rows from
      Nat.gcd_dvd_left _ _)] at he
    unfold finish
    rw [turn_eq hn hd hk _ hj,Relax.splice hn hst hd,ha]
    exact he
  rw [Relax.real_trim hn hd _ _ hj,ht _ hj]

def seed (m d : ℕ) (z : Vector) :=
  pick ((range d).filter (fun j => unitVec m d j = z)) 0

theorem leaf (hn : ∀ i, 0 < n i) (i : I) (hd : d ∣ spanOf n {i})
    (hz : z ∈ numeric n (.one i) d) :
    profile n {i} d (fun _ => seed (n i) d z) = z := by
  have hh := solve hn (T:=.one i) trivial hd
  obtain ⟨a,ha⟩ := hh.1 hz
  have he := Nat.pos_of_dvd_of_pos hd (span_pos hn _)
  rw [Plan.rows] at ha
  rw [span_one] at hd
  rw [profile_one hn i hd] at ha ⊢
  have hs : seed (n i) d z ∈ (range d).filter (fun j => unitVec (n i) d j = z) :=
    picked ⟨a i % d,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ he),ha⟩⟩ _
  obtain ⟨hx,h⟩ := mem_filter.mp hs
  rw [Nat.mod_eq_of_lt (mem_range.mp hx)]
  exact h

end
end Frontier.Backtrack
