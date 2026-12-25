import Frontier.Relax.Fibre

/-! A price comparison at a parent can see a synthetic left record
through the actual labels on the right, with all virtual rows. -/
namespace Frontier.Relax
open Finset Relabel Menu Orbit
open scoped Classical
noncomputable section
variable {I : Type*} {n : I → ℕ} {s t : Finset I} {d p q : ℕ}
variable {u v z : Vector} {U W A : Set Vector} {S : Finset Vector}

theorem mixed (hn : ∀ i, 0 < n i) (hp : 0 < p) (hd : d ∣ p.lcm (spanOf n t))
    (hu : Trim (p.gcd ((spanOf n t).lcm d)) u)
    (b : I → ℕ) (φ : Ink) {T : Test} (hT : Legal d T) :
    let q := spanOf n t
    let e := p.gcd (q.lcm d)
    let f := q.gcd (p.lcm d)
    response d (combine p q d u (profile n t f b)) φ T =
      observe (withTests n) (t.disjSum T) (q.lcm d) (fun x => u (x % e)) (Sum.elim b φ) := by
  dsimp only
  let G := free (withTests n) (t.disjSum T) (Sum.elim b φ)
  have hq := span_pos hn t
  have hd0 := Nat.pos_of_dvd_of_pos hd (Nat.lcm_pos hp hq)
  have he := Nat.lcm_pos hq hd0
  have hx : p.lcm ((spanOf n t).lcm d) = p.lcm (spanOf n t) :=
    (Nat.lcm_assoc _ _ _).symm.trans (Nat.lcm_eq_left hd)
  have h := combine_exact hp hq hd u (free n t b)
  rw [shared hp hq hd0,shared' hp hq hd0,stretch hp (Nat.gcd_dvd_left _ _) hu] at h
  unfold profile
  rw [h,see_profile hd0 hT]
  apply Eq.trans _ ((correlate hp he u G).trans ?_)
  · rw [hx]
    apply sum_congr rfl
    intro x _
    rw [free_mod]
    unfold G free
    rw [avoids_mod (ext_period n t hT),add_tests]
    by_cases h : Miss T φ x <;> simp [h]
  · unfold G observe free
    rw [stretch hp (Nat.gcd_dvd_left _ _) hu]
    apply sum_congr rfl
    intro x _
    split <;> simp

variable [DecidableEq I]

theorem total (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n (s ∪ t))
    (hu : Trim (transfer n s t d) u) (b : I → ℕ) (φ : Ink)
    (m : ℕ) (T : ℕ → Test) (hT : ∀ z < m, Legal d (T z)) :
    invoice d (combine (spanOf n s) (spanOf n t) d u (profile n t (transfer n t s d) b)) φ m T =
      ∑ z ∈ range m, observe (withTests n) (t.disjSum (T z)) ((spanOf n t).lcm d)
        (fun x => u (x % transfer n s t d)) (Sum.elim b φ) := by
  rw [span_union] at hd
  exact sum_congr rfl (fun z hz =>
    mixed hn (span_pos hn s) hd hu b φ (hT z (mem_range.mp hz)))

end
end Frontier.Relax
