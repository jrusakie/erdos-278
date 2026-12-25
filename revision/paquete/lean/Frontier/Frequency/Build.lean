import Frontier.Frequency.Request
import Frontier.Backtrack.Splice

/-! Reconstruction uses the same standard replies as for rays,
with the right request now read from the law calculation. -/
namespace Frontier.Frequency
open Finset Menu Rays Tariff Separation
open scoped Classical
noncomputable section
variable {d e f p q D : ℕ} {u v z : Vector} {L R S : Finset Vector}
variable {I : Type*} {n a b : I → ℕ} {s t : Finset I}
open Backtrack
variable [DecidableEq I] {l r T : Plan I}

theorem exists_reply (hn : ∀ i, 0 < n i) (hrt : r.Valid) (hst : Disjoint s r.rows)
    (hd : d ∣ spanOf n (s ∪ r.rows))
    (hl : Basis (Frontier.transfer n s r.rows d) (universeOf n s (Frontier.transfer n s r.rows d)) L)
    (hr : Basis (Frontier.transfer n r.rows s d) (universeOf n r.rows (Frontier.transfer n r.rows s d)) R)
    (hz : z ∈ blend (spanOf n s) (spanOf n r.rows) d L R)
    (hb : profile n r.rows (Frontier.transfer n r.rows s d) b =
      request (spanOf n s) (spanOf n r.rows) d L R z) :
    (options n s r d L b z).Nonempty := by
  obtain ⟨x,hx,b',hm,f,hf,hh⟩ := Frequency.respond hn hst hd hl hr hz hb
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
    (hz : z ∈ blend (spanOf n s) (spanOf n r.rows) d L R)
    (hb : profile n r.rows (Frontier.transfer n r.rows s d) b =
      request (spanOf n s) (spanOf n r.rows) d L R z) :
    let k := reply n s r d L b z
    k.1 ∈ L ∧ Orbit.Motion d k.2.2 ∧ fits n s r d b z k := by
  have hh : reply n s r d L b z ∈ options n s r d L b z :=
    picked (exists_reply hn hrt hst hd hl hr hz hb) _
  obtain ⟨hk,hc⟩ := mem_filter.mp hh
  obtain ⟨hx,hp⟩ := mem_product.mp hk
  exact ⟨hx,(mem_filter.mp (mem_product.mp hp).2).2,hc⟩

theorem leaf (hn : ∀ i, 0 < n i) (i : I) (hd : d ∣ spanOf n {i})
    (hz : z ∈ compute n (.one i) d) :
    profile n {i} d (fun _ => seed (n i) d z) = z := by
  have hh := Frequency.solve hn (T:=.one i) trivial hd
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

def build (n : I → ℕ) : Plan I → ℕ → Vector → (I → ℕ)
  | .empty, _, _ => fun _ => 0
  | .one i, d, z => fun _ => seed (n i) d z
  | .fork l r, d, z =>
    let e := Frontier.transfer n l.rows r.rows d
    let h := Frontier.transfer n r.rows l.rows d
    let L := compute n l e
    let R := compute n r h
    let v := request (spanOf n l.rows) (spanOf n r.rows) d L R z
    let b := build n r h v
    let k := reply n l.rows r d L b z
    let a := build n l e k.1
    finish n l.rows r d k a b

theorem construct (hn : ∀ i, 0 < n i) (ht : T.Valid) (hd : d ∣ spanOf n T.rows)
    (hz : z ∈ compute n T d) :
    profile n T.rows d (build n T d z) = z := by
  induction T generalizing z d with
  | empty =>
    obtain ⟨a,rfl⟩ := (Frequency.solve hn ht hd).1 hz
    exact agree _ _ (by simp [Plan.rows]) _
  | one i => exact Frequency.leaf hn i hd hz
  | fork l r il ir =>
    let e := Frontier.transfer n l.rows r.rows d
    let g := Frontier.transfer n r.rows l.rows d
    have he : e ∣ spanOf n l.rows := Nat.gcd_dvd_left _ _
    have hg : g ∣ spanOf n r.rows := Nat.gcd_dvd_left _ _
    have hl := Frequency.solve hn ht.1 he
    have hr := Frequency.solve hn ht.2.1 hg
    have hv := (stored hn ht.2.2 hd hl hr hz).2.1
    have hb := ir ht.2.1 hg hv
    obtain ⟨hx,hf,hm⟩ := Frequency.replied hn ht.2.1 ht.2.2 hd hl hr hz hb
    have ha := il ht.1 he hx
    obtain ⟨w,hw⟩ := (Frequency.solve hn ht hd).1 hz
    have htrim : Relax.Trim d z := hw ▸ Relax.real_trim hn hd w
    exact done hn ht.2.1 ht.2.2 hd htrim hf hm ha

end
end Frontier.Frequency
