import Frontier.Backtrack.Request

/-! The second request tries one left record, one low repaint and
one motion at a time. The recalculation on the right uses the same
tree, now with all labels prescribed. -/
namespace Frontier.Backtrack
open Finset Rays
open scoped Classical
noncomputable section
variable {p q d e : ℕ} {u v z f : Vector} {I : Type*} {n a b : I → ℕ} {s t : Finset I}
open Menu
variable {L R : Finset Vector} [DecidableEq I] {l r : Plan I}

abbrev Reply := Vector × Ink × Vector

def redo (n : I → ℕ) (s : Finset I) (r : Plan I) (d : ℕ) (b : I → ℕ) (φ : Ink) :=
  change n ((spanOf n r.rows).lcm d) (Frontier.transfer n s r.rows d) b φ

def fits (n : I → ℕ) (s : Finset I) (r : Plan I) (d : ℕ)
    (b : I → ℕ) (z : Vector) (k : Reply) :=
  ∀ j ∈ range d, combine (spanOf n s) (spanOf n r.rows) d k.1
    (replay n (redo n s r d b k.2.1) r (Frontier.transfer n r.rows s d)) (k.2.2 j) = z j

def options (n : I → ℕ) (s : Finset I) (r : Plan I) (d : ℕ) (L : Finset Vector)
    (b : I → ℕ) (z : Vector) :=
  (L ×ˢ (paints (Frontier.transfer n s r.rows d) ×ˢ motions d)).filter (fits n s r d b z)

def reply (n : I → ℕ) (s : Finset I) (r : Plan I) (d : ℕ) (L : Finset Vector)
    (b : I → ℕ) (z : Vector) : Reply :=
  pick (options n s r d L b z) (fun _ => 0,Prod.snd,id)

theorem exists_reply (hn : ∀ i, 0 < n i) (hrt : r.Valid) (hst : Disjoint s r.rows)
    (hd : d ∣ spanOf n (s ∪ r.rows))
    (hl : Basis (Frontier.transfer n s r.rows d) (universeOf n s (Frontier.transfer n s r.rows d)) L)
    (hr : Basis (Frontier.transfer n r.rows s d) (universeOf n r.rows (Frontier.transfer n r.rows s d)) R)
    (hz : z ∈ fuse (spanOf n s) (spanOf n r.rows) d L R)
    (hb : profile n r.rows (Frontier.transfer n r.rows s d) b =
      ask (spanOf n s) (spanOf n r.rows) d L R z) :
    (options n s r d L b z).Nonempty := by
  obtain ⟨x,hx,b',hm,f,hf,hh⟩ := respond hn hst hd hl hr hz hb
  have hd' := Nat.pos_of_dvd_of_pos hd (span_pos hn _)
  have he : Frontier.transfer n s r.rows d ∣ (spanOf n r.rows).lcm d := Nat.gcd_dvd_right _ _
  have ht : ∀ i ∈ r.rows, n i ∣ (spanOf n r.rows).lcm d :=
    fun i hi => (show n i ∣ spanOf n r.rows from dvd_lcm hi).trans (Nat.dvd_lcm_left _ _)
  obtain ⟨φ,hφ,hp⟩ := finite_change (Nat.lcm_pos (span_pos hn _) hd') he ht hm
    (Frontier.transfer n r.rows s d)
  obtain ⟨g,hg,hg'⟩ := padded hd' hf
  refine ⟨(x,φ,g),mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_product.mpr ⟨hφ,hg⟩⟩,?_⟩⟩
  intro j hj
  have hj' := mem_range.mp hj
  dsimp only [redo]
  rw [hg' _ hj',replay_eq hn hrt (show Frontier.transfer n r.rows s d ∣ spanOf n r.rows from
    Nat.gcd_dvd_left _ _),hp]
  exact hh j hj'

theorem replied (hn : ∀ i, 0 < n i) (hrt : r.Valid) (hst : Disjoint s r.rows)
    (hd : d ∣ spanOf n (s ∪ r.rows))
    (hl : Basis (Frontier.transfer n s r.rows d) (universeOf n s (Frontier.transfer n s r.rows d)) L)
    (hr : Basis (Frontier.transfer n r.rows s d) (universeOf n r.rows (Frontier.transfer n r.rows s d)) R)
    (hz : z ∈ fuse (spanOf n s) (spanOf n r.rows) d L R)
    (hb : profile n r.rows (Frontier.transfer n r.rows s d) b =
      ask (spanOf n s) (spanOf n r.rows) d L R z) :
    let k := reply n s r d L b z
    k.1 ∈ L ∧ Orbit.Motion d k.2.2 ∧ fits n s r d b z k := by
  have hh : reply n s r d L b z ∈ options n s r d L b z :=
    picked (exists_reply hn hrt hst hd hl hr hz hb) _
  obtain ⟨hk,hc⟩ := mem_filter.mp hh
  obtain ⟨hx,hp⟩ := mem_product.mp hk
  exact ⟨hx,(mem_filter.mp (mem_product.mp hp).2).2,hc⟩

end
end Frontier.Backtrack
