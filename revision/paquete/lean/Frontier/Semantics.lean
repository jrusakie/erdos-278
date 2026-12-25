import Frontier.Arithmetic
import Mathlib.Algebra.GCDMonoid.Finset

/-!
Meaning of a record. Row identifiers, not projected moduli, are the keys.
The profile is counted in the period of the row block alone.
-/
namespace Frontier
open Finset

def unitVec (n d a : ℕ) : Vector :=
  fun z => if z < d then n / d - (if z = a then 1 else 0) else 0

theorem uniform {d z : ℕ} (hz : z < d) (k : ℕ) :
    (∑ x ∈ range (d * k), if x % d = z then 1 else 0) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    have h : (∑ x ∈ range d, if (d * k + x) % d = z then 1 else 0) = 1 := by
      calc
        _ = ∑ x ∈ range d, if x = z then 1 else 0 := by
          apply sum_congr rfl
          intro x hx
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.mp hx)]
        _ = 1 := by simp [hz]
    rw [h]

theorem constant_project {n d z : ℕ} (hd : d ∣ n) (hz : z < d) :
    project n d (fun _ => 1) z = n / d := by
  simpa only [project, Nat.mul_div_cancel' hd] using uniform hz (n / d)

theorem project_out {p d z : ℕ} (hd : 0 < d) (hz : ¬z < d) (v : Vector) :
    project p d v z = 0 := by
  apply sum_eq_zero
  intro x _
  exact ite_eq_right (ne_of_lt ((Nat.mod_lt x hd).trans_le (le_of_not_gt hz)))

variable {I : Type*}

def spanOf (n : I → ℕ) (s : Finset I) : ℕ := s.lcm n

theorem span_union [DecidableEq I] (n : I → ℕ) (s t : Finset I) :
    spanOf n (s ∪ t) = Nat.lcm (spanOf n s) (spanOf n t) := by
  unfold spanOf
  rw [lcm_union]
  rfl

@[simp] theorem span_one (n : I → ℕ) (i : I) : spanOf n {i} = n i := by
  simp [spanOf]

@[simp] theorem span_empty (n : I → ℕ) : spanOf n ∅ = 1 := by simp [spanOf]

theorem span_pos {n : I → ℕ} (hn : ∀ i, 0 < n i) (s : Finset I) : 0 < spanOf n s :=
  Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i _ => (hn i).ne')

def avoids (n : I → ℕ) (s : Finset I) (a : I → ℕ) (x : ℕ) : Prop :=
  ∀ i ∈ s, x % n i ≠ a i % n i

open scoped Classical in
noncomputable def free (n : I → ℕ) (s : Finset I) (a : I → ℕ) : Vector :=
  fun x => if avoids n s a x then 1 else 0

noncomputable def profile (n : I → ℕ) (s : Finset I) (d : ℕ) (a : I → ℕ) : Vector :=
  project (spanOf n s) d (free n s a)

theorem free_mod (n : I → ℕ) (s : Finset I) (a : I → ℕ) (x : ℕ) :
    free n s a (x % spanOf n s) = free n s a x := by
  have he : avoids n s a (x % spanOf n s) ↔ avoids n s a x := by
    refine forall_congr' (fun i => forall_congr' (fun hi => ?_))
    rw [Nat.mod_mod_of_dvd _ (show n i ∣ spanOf n s from dvd_lcm hi)]
  classical
  unfold free
  exact if_congr he rfl rfl

theorem free_mul [DecidableEq I] (n : I → ℕ) (s t : Finset I) (a : I → ℕ) (x : ℕ) :
    free n (s ∪ t) a x = free n s a x * free n t a x := by
  have he : avoids n (s ∪ t) a x ↔ avoids n s a x ∧ avoids n t a x := by
    simp [avoids, or_imp, forall_and]
  by_cases hs : avoids n s a x <;> by_cases ht : avoids n t a x <;> simp [free, he, hs, ht]

theorem agree (n : I → ℕ) (s : Finset I) {a b : I → ℕ}
    (hab : ∀ i ∈ s, a i = b i) (d : ℕ) : profile n s d a = profile n s d b := by
  have he : free n s a = free n s b := by
    funext x
    have hh : avoids n s a x ↔ avoids n s b x := by
      refine forall_congr' (fun i => forall_congr' (fun hi => ?_))
      rw [hab i hi]
    classical
    unfold free
    exact if_congr hh rfl rfl
  rw [profile, he, profile]

theorem profile_empty (n : I → ℕ) (a : I → ℕ) {d : ℕ} (hd : d ∣ spanOf n ∅) :
    profile n ∅ d a = fun z => if z = 0 then 1 else 0 := by
  simp only [span_empty, Nat.dvd_one] at hd
  subst d
  funext z
  rw [profile, span_empty, project, sum_range_one]
  simp [free, avoids, eq_comm]

theorem profile_one {n : I → ℕ} (hn : ∀ i, 0 < n i)
    (i : I) {d : ℕ} (hd : d ∣ n i) (a : I → ℕ) :
    profile n {i} d a = unitVec (n i) d (a i % d) := by
  have hd0 := Nat.pos_of_dvd_of_pos hd (hn i)
  funext z
  unfold profile unitVec
  rw [span_one]
  by_cases hz : z < d
  · rw [ite_eq_left hz]
    have he : project (n i) d (free n {i} a) z + (if z = a i % d then 1 else 0) =
        project (n i) d (fun _ => 1) z := by
      have hh : (if z = a i % d then 1 else 0) =
          ∑ x ∈ range (n i), if a i % n i = x then (if x % d = z then 1 else 0) else 0 := by
        rw [sum_ite_eq, ite_eq_left (mem_range.mpr (Nat.mod_lt _ (hn i))),
          Nat.mod_mod_of_dvd _ hd]
        exact if_congr eq_comm rfl rfl
      rw [hh]
      unfold project
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x hx
      by_cases h : x = a i % n i
      · simp only [free, avoids, mem_singleton, forall_eq, Nat.mod_eq_of_lt (mem_range.mp hx)]
        simp [h]
      · simp [free, avoids, Nat.mod_eq_of_lt (mem_range.mp hx), h, Ne.symm h]
    rw [constant_project hd hz] at he
    exact Nat.eq_sub_of_add_eq he
  · rw [ite_eq_right hz, project_out hd0 hz]

/-- Every assignment induces the transition, irrespective of how it was found. -/
theorem profile_merge [DecidableEq I] {n : I → ℕ} (hn : ∀ i, 0 < n i)
    (s t : Finset I) {d : ℕ} (hd : d ∣ spanOf n (s ∪ t)) (a : I → ℕ) :
    let p := spanOf n s
    let q := spanOf n t
    let m := middle p q d
    profile n (s ∪ t) d a = combine p q d
      (profile n s (p.gcd m) a) (profile n t (q.gcd m) a) := by
  dsimp only
  rw [span_union] at hd
  unfold profile
  rw [span_union, combine_exact (span_pos hn s) (span_pos hn t) hd]
  simp only [free_mod, ← free_mul]

end Frontier
