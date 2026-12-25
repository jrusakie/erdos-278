import Frontier.Frequency.Find
import Frontier.Frequency.Basis

/-! A fourth rule. Before deletion it uses at most one numerical
candidate for each pair of representatives and each left repaint. -/
namespace Frontier.Frequency
open Finset Menu Rays Tariff Separation
open scoped Classical
noncomputable section
variable {d e f p q D : ℕ} {u v z : Vector} {L R S : Finset Vector}
variable {I : Type*} {n a b : I → ℕ} {s t : Finset I}
def start (p q d : ℕ) (L : Finset Vector) := prepare (p.gcd (q.lcm d)) L
def stage (p q d : ℕ) (L R : Finset Vector) :=
  trials p q d (start p q d L) R
def blend (p q d : ℕ) (L R : Finset Vector) :=
  unscale (start p q d L).1 (thin d (stage p q d L R))

theorem blend_size (p q : ℕ) (hd : 0 < d) (L R : Finset Vector) :
    (blend p q d L R).card ≤ L.card * (paints (p.gcd (q.lcm d))).card * R.card :=
  count _ (deletion hd (stage p q d L R))

variable [DecidableEq I] {l r T : Plan I}

def compute (n : I → ℕ) : Plan I → ℕ → Finset Vector
  | .empty, d => thin d {fun i => if i = 0 then 1 else 0}
  | .one i, d => thin d ((range d).image (unitVec (n i) d))
  | .fork a b, d =>
    blend (spanOf n a.rows) (spanOf n b.rows) d
      (compute n a (Frontier.transfer n a.rows b.rows d))
      (compute n b (Frontier.transfer n b.rows a.rows d))

omit [DecidableEq I] in
theorem prepared (hn : ∀ i, 0 < n i)
    (hl : Basis (Frontier.transfer n s t d) (universeOf n s (Frontier.transfer n s t d)) L) :
    Valid (start (spanOf n s) (spanOf n t) d L) :=
  ready hn (show Frontier.transfer n s t d ∣ spanOf n s from Nat.gcd_dvd_left _ _) hl

theorem solve (hn : ∀ i, 0 < n i) (ht : T.Valid) (hd : d ∣ spanOf n T.rows) :
    Basis d (universeOf n T.rows d) (compute n T d) := by
  induction T generalizing d with
  | empty =>
    rw [Plan.rows,Rays.empty n hd]
    exact deletion (Nat.pos_of_dvd_of_pos hd (span_pos hn _)) _
  | one i =>
    rw [Plan.rows,Rays.one hn i hd]
    exact deletion (Nat.pos_of_dvd_of_pos hd (span_pos hn _)) _
  | fork a b ha hb =>
    have h₁ := ha ht.1 (show Frontier.transfer n a.rows b.rows d ∣ spanOf n a.rows
      from Nat.gcd_dvd_left _ _)
    have h₂ := hb ht.2.1 (show Frontier.transfer n b.rows a.rows d ∣ spanOf n b.rows
      from Nat.gcd_dvd_left _ _)
    exact join hn ht.2.2 hd h₁ h₂ (prepared hn h₁)
      (deletion (Nat.pos_of_dvd_of_pos hd (span_pos hn _)) _)

theorem minimum (hn : ∀ i, 0 < n i) (ht : T.Valid) (hd : d ∣ spanOf n T.rows)
    (hS : (↑S : Set Vector) ⊆ universeOf n T.rows d)
    (hg : Generates d (↑S) (universeOf n T.rows d)) :
    (compute n T d).card ≤ S.card :=
  (property hn hd (solve hn ht hd)).2.1 _ hS hg

end
end Frontier.Frequency
