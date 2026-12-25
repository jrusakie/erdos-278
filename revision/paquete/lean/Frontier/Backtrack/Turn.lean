import Frontier.Backtrack.Permute
namespace Frontier.Backtrack
open Finset Rays
open scoped Classical
noncomputable section
variable {p q d e : ℕ} {u v z f : Vector} {I : Type*} {n a b : I → ℕ} {s t : Finset I}

def turn (q d : ℕ) (f : Vector) (a : I → ℕ) :=
  fun i => adjust q d (a i) (inverse d f (a i))

theorem turn_eq (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n s)
    (hf : Orbit.Motion d f) (a : I → ℕ) {x : ℕ} (hx : x < d) :
    profile n s d (turn (spanOf n s) d f a) x = profile n s d a (f x) := by
  have hp := span_pos hn s
  have h := Nat.pos_of_dvd_of_pos hd hp
  choose c _ hc using fun i => pack_repr hp hd (a i)
  let b := fun i => inverse d f (a i)
  have he : turn (spanOf n s) d f a = Cut.labels n s d b c :=
    funext fun i => adjust_pack hp hd (hc i) _
  have hs : profile n s d a = profile n s d (Cut.labels n s d (Cut.left d a) c) := by
    refine same (fun i hi => ?_) _
    unfold Cut.labels Cut.left
    rw [hc i]
    exact (Nat.mod_modEq _ _).symm.of_dvd (dvd_lcm hi)
  rw [he,hs,Cut.cell hn hd _ _ hx,Cut.cell hn hd _ _ (hf.lt hx)]
  have heq : slice n s d b x = slice n s d (Cut.left d a) (f x) := by
    refine filter_congr fun i _ => ?_
    have hb := back h hf (a i)
    have hh := hf.keep x hx _ hb.1 _ (Nat.gcd_dvd_right (n i) _)
    rw [hb.2] at hh
    exact hh
  rw [heq]

variable [DecidableEq I]

def replay (n : I → ℕ) (a : I → ℕ) : Plan I → ℕ → Vector
  | .empty, _ => fun z => if z = 0 then 1 else 0
  | .one i, d => unitVec (n i) d (a i % d)
  | .fork l r, d =>
    combine (spanOf n l.rows) (spanOf n r.rows) d
      (replay n a l (Frontier.transfer n l.rows r.rows d))
      (replay n a r (Frontier.transfer n r.rows l.rows d))

theorem replay_eq (hn : ∀ i, 0 < n i) {T : Plan I} (ht : T.Valid) (hd : d ∣ spanOf n T.rows)
    (a : I → ℕ) : replay n a T d = profile n T.rows d a := by
  induction T generalizing d with
  | empty => exact (profile_empty n a hd).symm
  | one i => exact (profile_one hn i (by simpa [Plan.rows] using hd) a).symm
  | fork l r hl hr =>
    have h₁ := hl ht.1 (show Frontier.transfer n l.rows r.rows d ∣ spanOf n l.rows
      from Nat.gcd_dvd_left _ _)
    have h₂ := hr ht.2.1 (show Frontier.transfer n r.rows l.rows d ∣ spanOf n r.rows
      from Nat.gcd_dvd_left _ _)
    rw [replay,h₁,h₂,← Relax.splice hn ht.2.2 hd,Cut.stitch_self]
    rfl

end
end Frontier.Backtrack
