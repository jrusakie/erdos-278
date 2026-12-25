import Frontier.Rays.Synthesis
import Frontier.Rays.Delete

/-! A recursive numerical solver propagating minimum menus only.
It uses finite sets of functions, with a choice of enumeration for
finite rows and tests. The executable Pareto solver is separate. -/
namespace Frontier.Rays
open Finset
open scoped Classical
noncomputable section
open Separation Menu
variable {d e p q D : ℕ} {u v z : Vector} {U W : Set Vector} {L R : Finset Vector}
open Relax
variable {S : Finset Vector} {I : Type*} {n : I → ℕ} {s t : Finset I}
variable [DecidableEq I] {T : Plan I}

def fuse (p q d : ℕ) (L R : Finset Vector) : Finset Vector :=
  output p q d L (thin d (raw p q d L R))

def numeric (n : I → ℕ) : Plan I → ℕ → Finset Vector
  | .empty, d => thin d {fun i => if i = 0 then 1 else 0}
  | .one i, d => thin d ((range d).image (unitVec (n i) d))
  | .fork a b, d =>
    fuse (spanOf n a.rows) (spanOf n b.rows) d
      (numeric n a (Frontier.transfer n a.rows b.rows d))
      (numeric n b (Frontier.transfer n b.rows a.rows d))

omit [DecidableEq I] in
theorem empty (n : I → ℕ) (hd : d ∣ spanOf n ∅) :
    universeOf n ∅ d =
      (↑({fun i => if i = 0 then 1 else 0} : Finset Vector) : Set Vector) := by
  ext u
  rw [mem_coe,mem_singleton]
  constructor
  · rintro ⟨a,rfl⟩
    exact profile_empty n a hd
  rintro rfl
  exact ⟨fun _ => 0,profile_empty n _ hd⟩

omit [DecidableEq I] in
theorem one (hn : ∀ i, 0 < n i) (i : I) (hd : d ∣ spanOf n {i}) :
    universeOf n {i} d = (↑((range d).image (unitVec (n i) d)) : Set Vector) := by
  rw [span_one] at hd
  have hp := Nat.pos_of_dvd_of_pos hd (hn i)
  ext u
  rw [mem_coe,mem_image]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a i % d,mem_range.mpr (Nat.mod_lt _ hp),(profile_one hn i hd a).symm⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨fun _ => x,(profile_one hn i hd _).trans
    (congrArg (unitVec (n i) d) (Nat.mod_eq_of_lt (mem_range.mp hx)))⟩

theorem solve (hn : ∀ i, 0 < n i) (ht : T.Valid) (hd : d ∣ spanOf n T.rows) :
    Basis d (universeOf n T.rows d) (numeric n T d) := by
  induction T generalizing d with
  | empty =>
    rw [Plan.rows,empty n hd]
    exact deletion (Nat.pos_of_dvd_of_pos hd (span_pos hn _)) _
  | one i =>
    rw [Plan.rows,one hn i hd]
    exact deletion (Nat.pos_of_dvd_of_pos hd (span_pos hn _)) _
  | fork a b ha hb =>
    have h₁ := ha ht.1 (show Frontier.transfer n a.rows b.rows d ∣ spanOf n a.rows
      from Nat.gcd_dvd_left _ _)
    have h₂ := hb ht.2.1 (show Frontier.transfer n b.rows a.rows d ∣ spanOf n b.rows
      from Nat.gcd_dvd_left _ _)
    exact basis hn ht.2.2 hd h₁ h₂ (deletion (Nat.pos_of_dvd_of_pos hd (span_pos hn _)) _)

omit [DecidableEq I] in
theorem fuse_size (p q : ℕ) (hd : 0 < d) (L R : Finset Vector) :
    (fuse p q d L R).card ≤ budget (p.gcd (q.lcm d)) L.card * R.card :=
  output_size (deletion hd _)

theorem minimum (hn : ∀ i, 0 < n i) (ht : T.Valid) (hd : d ∣ spanOf n T.rows)
    (hS : (↑S : Set Vector) ⊆ universeOf n T.rows d)
    (hg : Generates d (↑S) (universeOf n T.rows d)) :
    (numeric n T d).card ≤ S.card :=
  (property hn hd (solve hn ht hd)).2.1 _ hS hg

end
end Frontier.Rays
