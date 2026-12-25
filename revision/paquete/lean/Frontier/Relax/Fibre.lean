import Frontier.Relax.Recover

/-! A synthetic left profile is a projection of integral mass,
with no placement assumption. -/
namespace Frontier.Relax
open Finset Relabel Menu Orbit
open scoped Classical
noncomputable section
variable {I : Type*} {n : I → ℕ} {s t : Finset I} {d p q : ℕ}
variable {u v z : Vector} {U W A : Set Vector} {S : Finset Vector}

theorem shared (_hp : 0 < p) (hq : 0 < q) (hd : 0 < d) :
    p.gcd (middle p q d) = p.gcd (q.lcm d) := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans
      (Nat.lcm_dvd ((Nat.gcd_dvd_right _ _).trans (Nat.dvd_lcm_left _ _)) (Nat.dvd_lcm_right _ _)))
  apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
  apply (recover_dvd hq hd (Nat.gcd_dvd_right _ _)).trans
  exact Nat.lcm_dvd ((Nat.dvd_gcd ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
      (Nat.gcd_dvd_left _ _)).trans (Nat.dvd_lcm_left _ _))
    ((Nat.gcd_dvd_left _ _).trans (Nat.dvd_lcm_right _ _))

theorem shared' (hp : 0 < p) (hq : 0 < q) (hd : 0 < d) :
    q.gcd (middle p q d) = q.gcd (p.lcm d) := by
  rw [show middle p q d = middle q p d by unfold middle; rw [Nat.gcd_comm p q]]
  exact shared hq hp hd

theorem project_same (hd : 0 < d) (hu : Trim d u) : project d d u = u := by
  funext y
  by_cases h : y < d
  · have hh (x) (hx : x ∈ range d) : (if x % d = y then u x else 0) =
        if x = y then u x else 0 := by rw [Nat.mod_eq_of_lt (mem_range.mp hx)]
    unfold project
    rw [sum_congr rfl hh,sum_ite_eq',ite_eq_left (mem_range.mpr h)]
  exact (project_out hd h _).trans (hu y h).symm

theorem stretch (hp : 0 < p) (hd : d ∣ p) (hu : Trim d u) : project p d u = u := by
  have he := Nat.pos_of_dvd_of_pos hd hp
  refine Eq.trans ?_ (project_same he hu)
  funext y
  symm
  exact sum_subset (range_mono (Nat.le_of_dvd hp hd)) (fun x _ hx => by
    simp [hu x (fun h => hx (mem_range.mpr h))])

variable [DecidableEq I]

theorem splice (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : d ∣ spanOf n (s ∪ t)) (a b : I → ℕ) :
    profile n (s ∪ t) d (stitch s a b) = combine (spanOf n s) (spanOf n t) d
      (profile n s (transfer n s t d) a) (profile n t (transfer n t s d) b) := by
  have hp := span_pos hn s
  have hq := span_pos hn t
  have he := Nat.pos_of_dvd_of_pos hd (span_pos hn _)
  rw [stitch_profile hn hst hd, shared hp hq he, shared' hp hq he]
  rfl

end
end Frontier.Relax
