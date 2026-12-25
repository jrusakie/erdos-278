import Frontier.Backtrack.Splice

/-! No optimization over a subtree occurs during recovery. Visit the
right child once, search the finite list of local replies, visit the
left child once and lift the congruence permutation. -/
namespace Frontier.Backtrack
open Finset Rays
open scoped Classical
noncomputable section
variable {p q d e : ℕ} {u v z f : Vector} {I : Type*} {n a b : I → ℕ} {s t : Finset I}
open Menu
variable {L R : Finset Vector} [DecidableEq I] {l r : Plan I}
variable {T : Plan I}

def build (n : I → ℕ) : Plan I → ℕ → Vector → (I → ℕ)
  | .empty, _, _ => fun _ => 0
  | .one i, d, z => fun _ => seed (n i) d z
  | .fork l r, d, z =>
    let e := Frontier.transfer n l.rows r.rows d
    let h := Frontier.transfer n r.rows l.rows d
    let L := numeric n l e
    let R := numeric n r h
    let v := ask (spanOf n l.rows) (spanOf n r.rows) d L R z
    let b := build n r h v
    let k := reply n l.rows r d L b z
    let a := build n l e k.1
    finish n l.rows r d k a b

theorem construct (hn : ∀ i, 0 < n i) (ht : T.Valid) (hd : d ∣ spanOf n T.rows)
    (hz : z ∈ numeric n T d) :
    profile n T.rows d (build n T d z) = z := by
  induction T generalizing z d with
  | empty =>
    obtain ⟨a,rfl⟩ := (solve hn ht hd).1 hz
    exact agree _ _ (by simp [Plan.rows]) _
  | one i => exact leaf hn i hd hz
  | fork l r il ir =>
    let e := Frontier.transfer n l.rows r.rows d
    let g := Frontier.transfer n r.rows l.rows d
    have he : e ∣ spanOf n l.rows := Nat.gcd_dvd_left _ _
    have hg : g ∣ spanOf n r.rows := Nat.gcd_dvd_left _ _
    have hl := solve hn ht.1 he
    have hr := solve hn ht.2.1 hg
    have hv := (origin hn ht.2.2 hd hl hr hz).1
    have hb := ir ht.2.1 hg hv
    obtain ⟨hx,hf,hm⟩ := replied hn ht.2.1 ht.2.2 hd hl hr hz hb
    have ha := il ht.1 he hx
    obtain ⟨w,hw⟩ := (solve hn ht hd).1 hz
    have htrim : Relax.Trim d z := hw ▸ Relax.real_trim hn hd w
    exact done hn ht.2.1 ht.2.2 hd htrim hf hm ha

end
end Frontier.Backtrack
