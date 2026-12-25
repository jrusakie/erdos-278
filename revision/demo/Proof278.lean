/-
Erdős #278. Maximum coverage, attaining residues and the known minimum.
Standalone review file for Lean and Mathlib v4.34.1.
Only Mathlib modules are imported. The last section checks both statement
types, the answer and the witness by definitional equality.

Assembled by demo/compact.py from the eleven core modules in the local
review package and the corresponding excerpt of the statement comparison.
The project and manuscript acknowledge earlier work of J. Rusakiewicz.
OpenAI Codex (GPT-6) developed this proof in the individual research session.
Formal Conjectures definitions and statements are adapted as marked.
See paquete/NOTICE and paquete/spec/LICENSE.apache-2.0 for attribution.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Nat.ChineseRemainder

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- Frontier.Arithmetic
/-!
Projection and exact gluing on a common congruence interface.
All the sums have natural coefficients. No spectrum or optimisation is imported.
-/
namespace Frontier
open Finset

abbrev Vector := ℕ → ℕ

/-- Aggregate a function on a period into congruence fibres. -/
def project (p d : ℕ) (v : Vector) : Vector :=
  fun z => ∑ x ∈ range p, if x % d = z then v x else 0

def middle (p q d : ℕ) : ℕ := Nat.lcm (Nat.gcd p q) d

def combine (p q d : ℕ) (v w : Vector) : Vector :=
  let t := middle p q d
  project t d (fun u => v (u % Nat.gcd p t) * w (u % Nat.gcd q t))

def Below (d : ℕ) (v w : Vector) : Prop := ∀ z < d, v z ≤ w z

theorem Below.trans {d : ℕ} {u v w : Vector}
    (huv : Below d u v) (hvw : Below d v w) : Below d u w :=
  fun z hz => (huv z hz).trans (hvw z hz)

theorem Below.refl (d : ℕ) (v : Vector) : Below d v v := fun _ _ => le_rfl

theorem combine_mono {p q d : ℕ} (hp : 0 < p) (hq : 0 < q)
    {v v' w w' : Vector}
    (hl : Below (p.gcd (middle p q d)) v v')
    (hr : Below (q.gcd (middle p q d)) w w') :
    Below d (combine p q d v w) (combine p q d v' w') := by
  intro z _
  simp only [combine, project]
  apply sum_le_sum
  intro u _
  split
  · exact Nat.mul_le_mul (hl _ (Nat.mod_lt _ (Nat.gcd_pos_of_pos_left _ hp)))
      (hr _ (Nat.mod_lt _ (Nat.gcd_pos_of_pos_left _ hq)))
  · exact le_rfl

theorem middle_dvd {p q d : ℕ} (hd : d ∣ p.lcm q) : middle p q d ∣ p.lcm q :=
  Nat.lcm_dvd ((Nat.gcd_dvd_left p q).trans (Nat.dvd_lcm_left p q)) hd

theorem prime_pow_lcm {p q a k : ℕ} (hp : 0 < p) (hq : 0 < q) (ha : Nat.Prime a)
    (h : a ^ k ∣ p.lcm q) : a ^ k ∣ p ∨ a ^ k ∣ q := by
  rw [ha.pow_dvd_iff_le_factorization hp.ne', ha.pow_dvd_iff_le_factorization hq.ne']
  rw [ha.pow_dvd_iff_le_factorization (Nat.lcm_pos hp hq).ne',
      Nat.factorization_lcm hp.ne' hq.ne', Finsupp.sup_apply] at h
  exact le_max_iff.mp h

/-- Every part of t is visible in at least one of the two projections. -/
theorem recover_dvd {p q t : ℕ} (hp : 0 < p) (hq : 0 < q) (ht : t ∣ p.lcm q) :
    t ∣ Nat.lcm (p.gcd t) (q.gcd t) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro a k ha h
  rcases prime_pow_lcm hp hq ha (h.trans ht) with hl | hr
  · exact (Nat.dvd_gcd hl h).trans (Nat.dvd_lcm_left _ _)
  · exact (Nat.dvd_gcd hr h).trans (Nat.dvd_lcm_right _ _)

/-- Within one middle fibre there is a genuine Cartesian product,
even when the two moduli have common factors. -/
theorem fibre_product {p q t u : ℕ} (hp : 0 < p) (hq : 0 < q)
    (ht : t ∣ p.lcm q) (hk : p.gcd q ∣ t) (hu : u < t) (F G : Vector) :
    project (p.lcm q) t (fun x => F (x % p) * G (x % q)) u =
      project p (p.gcd t) F (u % (p.gcd t)) *
      project q (q.gcd t) G (u % (q.gcd t)) := by
  simp only [project, ← sum_filter]
  rw [sum_mul_sum, ← sum_product']
  refine sum_bij (fun x _ => (x % p, x % q)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    have hu' : x ≡ u [MOD t] := (mem_filter.mp hx).2.trans (Nat.mod_eq_of_lt hu).symm
    rw [mem_product]
    exact ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt x hp),
      (Nat.mod_modEq x p).of_dvd (Nat.gcd_dvd_left p t) |>.trans
        (hu'.of_dvd (Nat.gcd_dvd_right p t))⟩,
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt x hq),
      (Nat.mod_modEq x q).of_dvd (Nat.gcd_dvd_left q t) |>.trans
        (hu'.of_dvd (Nat.gcd_dvd_right q t))⟩⟩
  · intro x hx y hy he
    exact (Nat.mod_lcm (show x ≡ y [MOD p] from congrArg Prod.fst he)
      (show x ≡ y [MOD q] from congrArg Prod.snd he)).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp hx).1) (mem_range.mp (mem_filter.mp hy).1)
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨ha',ha''⟩ := mem_filter.mp ha
    obtain ⟨hb',hb''⟩ := mem_filter.mp hb
    have ha₁ : a ≡ u [MOD p.gcd t] := ha''
    have hb₁ : b ≡ u [MOD q.gcd t] := hb''
    have hab' : a ≡ b [MOD p.gcd q] :=
      (ha₁.of_dvd (Nat.dvd_gcd (Nat.gcd_dvd_left p q) hk)).trans
        (hb₁.of_dvd (Nat.dvd_gcd (Nat.gcd_dvd_right p q) hk)).symm
    let x := Nat.chineseRemainder' hab'
    have hxu : x.val ≡ u [MOD t] := (Nat.mod_lcm
      ((x.property.1.of_dvd (Nat.gcd_dvd_left p t)).trans ha₁)
      ((x.property.2.of_dvd (Nat.gcd_dvd_left q t)).trans hb₁)).of_dvd
        (recover_dvd hp hq ht)
    refine ⟨x.val, mem_filter.mpr ⟨mem_range.mpr
      (Nat.chineseRemainder'_lt_lcm hab' hp.ne' hq.ne'), ?_⟩, Prod.ext ?_ ?_⟩
    · exact (show x.val % t = u % t from hxu).trans (Nat.mod_eq_of_lt hu)
    · exact (show x.val % p = a % p from x.property.1).trans (Nat.mod_eq_of_lt (mem_range.mp ha'))
    · exact (show x.val % q = b % q from x.property.2).trans (Nat.mod_eq_of_lt (mem_range.mp hb'))

theorem project_project {p t d : ℕ} (ht : 0 < t) (hd : d ∣ t) (F : Vector) :
    project t d (project p t F) = project p d F := by
  funext z
  rw [project, ← sum_filter]
  unfold project
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_ite_eq]
  simp [Nat.mod_lt x ht, Nat.mod_mod_of_dvd x hd]

/-- The arithmetic transition. No residues need be aligned between row blocks. -/
theorem combine_exact {p q d : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hd : d ∣ p.lcm q) (F G : Vector) :
    combine p q d (project p (p.gcd (middle p q d)) F)
      (project q (q.gcd (middle p q d)) G) =
    project (p.lcm q) d (fun x => F (x % p) * G (x % q)) := by
  have ht := middle_dvd hd
  have ht0 := Nat.pos_of_dvd_of_pos ht (Nat.lcm_pos hp hq)
  rw [← project_project ht0 (Nat.dvd_lcm_right (p.gcd q) d)]
  funext z
  unfold combine
  conv_lhs => rw [project]
  conv_rhs => rw [project]
  apply sum_congr rfl
  intro u hu
  rw [fibre_product hp hq ht (Nat.dvd_lcm_left _ _) (mem_range.mp hu)]

end Frontier

-- Frontier.Semantics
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

-- Frontier.Prune
/-! An executable Pareto frontier. Every surviving record keeps its own labels. -/
namespace Frontier

structure Entry (I : Type*) where
  vec : Vector
  lab : I → ℕ

variable {I : Type*}

def beats (d : ℕ) (u v : Entry I) : Bool :=
  (List.range d).all fun z => decide (u.vec z ≤ v.vec z)

@[simp] theorem beats_iff {d : ℕ} {u v : Entry I} :
    beats d u v = true ↔ Below d u.vec v.vec := by
  simp [beats, Below, List.all_eq_true]

@[simp] theorem beats_false {d : ℕ} {u v : Entry I} :
    beats d u v = false ↔ ¬Below d u.vec v.vec := by
  rw [← beats_iff]
  cases beats d u v <;> decide

def prune (d : ℕ) : List (Entry I) → List (Entry I)
  | [] => []
  | v :: vs =>
    let ts := prune d vs
    if ts.any (fun w => beats d w v) then ts else
      v :: ts.filter (fun w => !(beats d v w))

theorem prune_subset (d : ℕ) (vs : List (Entry I)) : prune d vs ⊆ vs := by
  induction vs with
  | nil => exact List.Subset.refl _
  | cons v vs ih =>
    rw [prune]
    intro x hx
    split at hx
    · exact List.mem_cons_of_mem _ (ih hx)
    · rcases List.mem_cons.mp hx with h|h
      · exact List.mem_cons.mpr (.inl h)
      · exact List.mem_cons_of_mem _ (ih (List.mem_filter.mp h).1)

theorem prune_covers (d : ℕ) (vs : List (Entry I)) {x : Entry I} (hx : x ∈ vs) :
    ∃ y ∈ prune d vs, Below d y.vec x.vec := by
  induction vs with
  | nil => simp at hx
  | cons v vs ih =>
    rw [prune]
    split
    next ht =>
      rcases List.mem_cons.mp hx with he|h
      · subst x
        simpa only [List.any_eq_true, beats_iff] using ht
      · exact ih h
    next =>
      rcases List.mem_cons.mp hx with he|h
      · subst x
        exact ⟨v, List.mem_cons_self, Below.refl _ _⟩
      obtain ⟨w, hw, hle⟩ := ih h
      by_cases hv : Below d v.vec w.vec
      · exact ⟨v, List.mem_cons_self, hv.trans hle⟩
      · exact ⟨w, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hw, by simp [hv]⟩), hle⟩

def apart (d : ℕ) (x y : Entry I) : Prop :=
  ¬ Below d x.vec y.vec ∧ ¬ Below d y.vec x.vec

theorem prune_apart (d : ℕ) (vs : List (Entry I)) :
    (prune d vs).Pairwise (apart d) := by
  induction vs with
  | nil => simp [prune]
  | cons v vs ih =>
    rw [prune]
    split
    · exact ih
    next ht =>
      simp only [List.any_eq_true, beats_iff, not_exists, not_and] at ht
      rw [List.pairwise_cons]
      refine ⟨?_, ih.filter _⟩
      intro w hw
      obtain ⟨hm,hb⟩ := List.mem_filter.mp hw
      exact ⟨by simpa using hb, ht _ hm⟩

theorem prune_scalar (vs : List (Entry I)) (x : Entry I) (hx : x ∈ prune 1 vs) :
    prune 1 vs = [x] := by
  have ha := prune_apart 1 vs
  cases h : prune 1 vs with
  | nil => simp [h] at hx
  | cons y ys =>
    rw [h] at hx ha
    cases ys with
    | nil => simp at hx; rw [hx]
    | cons z zs =>
      have hz := (List.pairwise_cons.mp ha).1 z List.mem_cons_self
      have hb (a b : Vector) (hle : a 0 ≤ b 0) : Below 1 a b := by
        intro k hk
        obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
        exact hle
      rcases le_total (y.vec 0) (z.vec 0) with hle|hle
      · exact (hz.1 (hb _ _ hle)).elim
      · exact (hz.2 (hb _ _ hle)).elim

end Frontier

-- Frontier.Tree
/-! A numeric tree evaluation. The tests use vector coordinates only. -/
namespace Frontier

inductive Plan (I : Type*) where
  | empty
  | one (i : I)
  | fork (l r : Plan I)

variable {I : Type*} [DecidableEq I]

namespace Plan

def rows : Plan I → Finset I
  | .empty => ∅
  | .one i => {i}
  | .fork l r => l.rows ∪ r.rows

def Valid : Plan I → Prop
  | .empty => True
  | .one _ => True
  | .fork l r => l.Valid ∧ r.Valid ∧ Disjoint l.rows r.rows

def ofList : List I → Plan I
  | [] => .empty
  | i :: is => .fork (.one i) (ofList is)

@[simp] theorem ofList_rows (l : List I) : (ofList l).rows = l.toFinset := by
  induction l with
  | nil => simp [ofList, rows]
  | cons i l ih => simp [ofList, rows, ih]

theorem ofList_valid (l : List I) (h : l.Nodup) : (ofList l).Valid := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp h
    exact ⟨trivial, ih hl, by simp [rows, hi]⟩

end Plan

/-- Materialise the bounded vector once instead of expanding a subtree on each access. -/
def remember (d : ℕ) (v : Vector) (a : I → ℕ) : Entry I :=
  let cache := Array.ofFn (fun j : Fin d => v j.val)
  ⟨fun z => if h : z < d then cache[z]'(by simpa [cache] using h) else 0, a⟩

omit [DecidableEq I] in
theorem remember_eq {d : ℕ} (v : Vector) (a : I → ℕ) (h : ∀ z, ¬z < d → v z = 0) :
    (remember d v a).vec = v := by
  funext z
  by_cases hz : z < d
  · simp [remember, hz]
  · simp [remember, hz, h z hz]

def stitch (s : Finset I) (a b : I → ℕ) : I → ℕ := fun i => if i ∈ s then a i else b i

def glue (s : Finset I) (p q d : ℕ) (x y : Entry I) : Entry I :=
  remember d (combine p q d x.vec y.vec) (stitch s x.lab y.lab)

theorem glue_vec {s : Finset I} {p q d : ℕ} (hd : 0 < d) (x y : Entry I) :
    (glue s p q d x y).vec = combine p q d x.vec y.vec :=
  remember_eq _ _ (fun _ hz => project_out hd hz _)

/-- Leaf choices have only d names, even if the original modulus is much larger. -/
def seeds (_i : I) (k d : ℕ) : List (Entry I) :=
  (List.range d).map fun a => ⟨unitVec k d a, fun _ => a⟩

def splice (s : Finset I) (p q d : ℕ) (xs ys : List (Entry I)) : List (Entry I) :=
  xs.flatMap fun x => ys.map fun y => glue s p q d x y

def table (n : I → ℕ) : Plan I → ℕ → List (Entry I)
  | .empty, d => prune d [⟨fun z => if z = 0 then 1 else 0, fun _ => 0⟩]
  | .one i, d => prune d (seeds i (n i) d)
  | .fork l r, d =>
    let p := spanOf n l.rows
    let q := spanOf n r.rows
    let m := middle p q d
    prune d (splice l.rows p q d (table n l (p.gcd m)) (table n r (q.gcd m)))

def winner (n : I → ℕ) (t : Plan I) : Entry I :=
  (table n t 1).headD ⟨fun _ => 0, fun _ => 0⟩

def holes (n : I → ℕ) (t : Plan I) := (winner n t).vec 0

def witness (n : I → ℕ) (t : Plan I) : I → ℕ := (winner n t).lab

theorem scalar {n : I → ℕ} {t : Plan I} {x : Entry I} (hx : x ∈ table n t 1) :
    table n t 1 = [x] := by
  cases t <;> rw [table] at hx ⊢ <;> exact prune_scalar _ x hx

theorem is_winner {n : I → ℕ} {t : Plan I} {x : Entry I} (hx : x ∈ table n t 1) :
    winner n t = x := by rw [winner, scalar hx]; rfl

end Frontier

-- Frontier.Correct
/-!
Two directions of the induction. An entry certifies an actual assignment.
For every assignment one entry is no worse on the entire interface.
-/
namespace Frontier
open Finset
variable {I : Type*} [DecidableEq I] {n : I → ℕ}

theorem stitch_profile (hn : ∀ i, 0 < n i)
    {s t : Finset I} (hst : Disjoint s t)
    {d : ℕ} (hd : d ∣ spanOf n (s ∪ t)) (a b : I → ℕ) :
    let p := spanOf n s
    let q := spanOf n t
    let m := middle p q d
    profile n (s ∪ t) d (stitch s a b) = combine p q d
      (profile n s (p.gcd m) a) (profile n t (q.gcd m) b) := by
  have ha : ∀ i ∈ s, stitch s a b i = a i := fun i hi => ite_eq_left hi
  have hb : ∀ i ∈ t, stitch s a b i = b i :=
    fun i hi => ite_eq_right (fun hs => disjoint_left.mp hst hs hi)
  dsimp only
  rw [profile_merge hn s t hd, agree n s ha, agree n t hb]

theorem sound (hn : ∀ i, 0 < n i) (T : Plan I) (hT : T.Valid)
    {d : ℕ} (hd : d ∣ spanOf n T.rows) {x : Entry I} (hx : x ∈ table n T d) :
    x.vec = profile n T.rows d x.lab := by
  induction T generalizing d x with
  | empty =>
    rw [table] at hx
    have hm := prune_subset _ _ hx
    obtain rfl := List.mem_singleton.mp hm
    exact (profile_empty n _ hd).symm
  | one i =>
    rw [table] at hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (prune_subset _ _ hx)
    simp only [Plan.rows, span_one] at hd
    rw [Plan.rows, profile_one hn i hd]
    simp only [Nat.mod_eq_of_lt (List.mem_range.mp ha)]
  | fork L R hl hr =>
    rw [Plan.Valid] at hT
    rw [Plan.rows] at hd ⊢
    rw [table] at hx
    obtain ⟨a, ha, hb'⟩ := List.mem_flatMap.mp (prune_subset _ _ hx)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
    have hpos := Nat.pos_of_dvd_of_pos hd (span_pos hn _)
    have hla := hl hT.1 (Nat.gcd_dvd_left _ _) ha
    have hrb := hr hT.2.1 (Nat.gcd_dvd_left _ _) hb
    rw [glue_vec hpos, hla, hrb]
    exact (stitch_profile hn hT.2.2 hd _ _).symm

theorem complete (hn : ∀ i, 0 < n i) (T : Plan I)
    {d : ℕ} (hd : d ∣ spanOf n T.rows) (a : I → ℕ) :
    ∃ x ∈ table n T d, Below d x.vec (profile n T.rows d a) := by
  induction T generalizing d with
  | empty =>
    rw [table, Plan.rows, profile_empty n a hd]
    exact prune_covers d _ List.mem_cons_self
  | one i =>
    rw [table, Plan.rows]
    simp only [Plan.rows, span_one] at hd
    rw [profile_one hn i hd]
    have hpos := Nat.pos_of_dvd_of_pos hd (hn i)
    apply prune_covers d _ (x := ⟨unitVec (n i) d (a i % d), fun _ => a i % d⟩)
    exact List.mem_map.mpr ⟨a i % d, List.mem_range.mpr (Nat.mod_lt _ hpos), rfl⟩
  | fork L R hl hr =>
    rw [Plan.rows] at hd ⊢
    let p := spanOf n L.rows
    let q := spanOf n R.rows
    let m := middle p q d
    obtain ⟨x, hx, hx'⟩ := hl (Nat.gcd_dvd_left p m)
    obtain ⟨y, hy, hy'⟩ := hr (Nat.gcd_dvd_left q m)
    have hmem : glue L.rows p q d x y ∈ splice L.rows p q d
        (table n L (p.gcd m)) (table n R (q.gcd m)) :=
      List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩
    obtain ⟨w, hw, hle⟩ := prune_covers d _ hmem
    rw [table, profile_merge hn _ _ hd]
    refine ⟨w, hw, hle.trans ?_⟩
    rw [glue_vec (Nat.pos_of_dvd_of_pos hd (span_pos hn _))]
    exact combine_mono (span_pos hn _) (span_pos hn _) hx' hy'

theorem root_optimal (hn : ∀ i, 0 < n i) (T : Plan I) (hT : T.Valid) :
    (profile n T.rows 1 (witness n T) 0 = holes n T) ∧
    (∀ a, holes n T ≤ profile n T.rows 1 a 0) := by
  constructor
  · obtain ⟨x, hx, _⟩ := complete hn T (one_dvd _) (fun _ => 0)
    rw [witness, holes, is_winner hx, sound hn T hT (one_dvd _) hx]
  · intro a
    obtain ⟨x, hx, hle⟩ := complete hn T (one_dvd _) a
    rw [holes, is_winner hx]
    exact hle 0 Nat.zero_lt_one

omit [DecidableEq I] in
theorem scalar_count (s : Finset I) (a : I → ℕ) :
    profile n s 1 a 0 = ∑ x ∈ range (spanOf n s), free n s a x := by
  simp [profile, project, Nat.mod_one]

end Frontier

-- Frontier.Statement
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
-- Adapted 2026-12-24. Only the two definitions below are reproduced.
-- The utility import, module syntax and category annotations are omitted.

namespace CongruenceCovering

open Filter Topology

variable {ι : Type*} [Fintype ι]

/-- `x` is covered by the system of congruences `x ≡ a i (mod n i)`. -/
def Covered (n : ι → ℕ) (a : ι → ℤ) (x : ℤ) : Prop := ∃ i, x ≡ a i [ZMOD n i]

open Classical in
/-- A set `s ⊆ ℕ` has natural density `δ`. -/
def HasNatDensity (s : Set ℕ) (δ : ℝ) : Prop :=
  Tendsto (fun N : ℕ => (((Finset.range N).filter (· ∈ s)).card : ℝ) / N) atTop (𝓝 δ)

end CongruenceCovering

/-! Limits and the elementary complement identity. The block argument adapts
J. Rusakiewicz, erdos-278, cb4b2f8, Density.lean. No import of that project. -/
namespace Frontier
open Filter Topology Finset CongruenceCovering
open scoped Classical
noncomputable section

def tally (P : ℕ → Prop) (N : ℕ) := ((range N).filter P).card

theorem tally_blocks {P : ℕ → Prop} {L : ℕ} (h : ∀ x, P (L + x) ↔ P x) (q r : ℕ) :
    tally P (L * q + r) = q * tally P L + tally P r := by
  have add (m : ℕ) : tally P (L + m) = tally P L + tally P m := by
    unfold tally
    simp only [card_filter]
    rw [sum_range_add]
    congr 1
    apply sum_congr rfl
    intro i _
    exact if_congr (h i) rfl rfl
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Nat.add_comm (L * q) L, Nat.add_assoc, add,
        ih, Nat.succ_mul, ← Nat.add_assoc, Nat.add_comm (tally P L)]

theorem periodic_limit {P : ℕ → Prop} {L : ℕ} (hL : 0 < L)
    (h : ∀ x, P (L + x) ↔ P x) :
    HasNatDensity {x | P x} ((tally P L : ℝ) / L) := by
  have hc : Tendsto (fun N : ℕ => (tally P (N % L) : ℝ) / N) atTop (𝓝 0) := by
    refine tendsto_bdd_div_atTop_nhds_zero (b := 0) (B := (L : ℝ))
      (.of_forall fun _ => Nat.cast_nonneg _) (.of_forall fun n => ?_) tendsto_natCast_atTop_atTop
    apply Nat.cast_le.mpr
    exact (card_filter_le _ _).trans ((card_range _).le.trans (Nat.mod_lt _ hL).le)
  have he := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_mod_div_atTop_nhds_zero_nat hL)).mul_const ((tally P L : ℝ) / L)
  have hh := he.add hc
  rw [sub_zero, one_mul, add_zero] at hh
  change Tendsto (fun N : ℕ => (tally P N : ℝ) / N) atTop _
  apply hh.congr'
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with N hN
  have hr : tally P N = (N / L) * tally P L + tally P (N % L) := by
    simpa only [Nat.div_add_mod] using tally_blocks h (N / L) (N % L)
  rw [hr, Nat.cast_add, Nat.cast_mul]
  have hL' := Nat.cast_ne_zero (R := ℝ) |>.mpr hL.ne'
  have hN' := Nat.cast_ne_zero (R := ℝ) |>.mpr hN
  have hq : (L : ℝ) * ((N / L : ℕ) : ℝ) + ((N % L : ℕ) : ℝ) = N := by
    exact_mod_cast Nat.div_add_mod N L
  field_simp
  rw [← hq]
  ring

variable {I : Type*} [Fintype I]

def period (n : I → ℕ) := spanOf n univ
def count (n : I → ℕ) (a : I → ℤ) := tally (fun x : ℕ => Covered n a x) (period n)
def dens (n : I → ℕ) (a : I → ℤ) : ℝ := (count n a : ℝ) / period n

theorem limits {n : I → ℕ} (hn : ∀ i, 0 < n i) (a : I → ℤ) :
    HasNatDensity {x : ℕ | Covered n a x} (dens n a) := by
  apply periodic_limit (span_pos hn univ)
  intro x
  unfold Covered
  apply exists_congr
  intro i
  have hd : (n i : ℤ) ∣ (spanOf n univ : ℤ) := by
    exact_mod_cast (show n i ∣ spanOf n univ from dvd_lcm (mem_univ i))
  have he : ((spanOf n univ + x : ℕ) : ℤ) ≡ x [ZMOD n i] := by
    rw [Nat.cast_add, Int.add_modEq_right_iff]
    exact hd
  exact ⟨fun h => he.symm.trans h, fun h => he.trans h⟩

/-- Canonical representatives, including for negative input integers. -/
def reduce (n : I → ℕ) (a : I → ℤ) (i : I) := (a i % (n i : ℤ)).toNat

theorem reduce_iff {n : I → ℕ} (hn : ∀ i, 0 < n i) (a : I → ℤ) (x : ℕ) :
    ¬ Covered n a x ↔ avoids n univ (reduce n a) x := by
  have he (i : I) : (x : ℤ) ≡ a i [ZMOD n i] ↔ x % n i = reduce n a i % n i := by
    change _ ↔ x ≡ reduce n a i [MOD n i]
    rw [← Int.natCast_modEq_iff, reduce, Int.toNat_of_nonneg
      (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (hn i).ne'))]
    simp only [Int.ModEq, Int.emod_emod]
  simp [Covered, avoids, he]

theorem tally_complement {n : I → ℕ} {a : I → ℤ} {b : I → ℕ}
    (h : ∀ x : ℕ, ¬ Covered n a x ↔ avoids n univ b x) :
    count n a + profile n univ 1 b 0 = period n := by
  rw [scalar_count]
  have he : (∑ x ∈ range (spanOf n univ), free n univ b x) =
      ((range (period n)).filter fun x : ℕ => ¬ Covered n a x).card := by
    rw [card_filter]
    apply sum_congr rfl
    intro x _
    unfold free
    exact if_congr (h x).symm rfl rfl
  rw [he]
  exact (card_filter_add_card_filter_not (s := range (period n))
    (fun x : ℕ => Covered n a x)).trans (card_range _)

theorem lift_complement (n : I → ℕ) (a : I → ℕ) :
    count n (fun i => (a i : ℤ)) + profile n univ 1 a 0 = period n := by
  apply tally_complement
  intro x
  simp [Covered, avoids, Int.natCast_modEq_iff, Nat.ModEq]

end
end Frontier

-- Frontier.Maximum
/-! Any valid binary tree gives an attaining choice and a universal bound.
For the public value use the descending list, accumulating the smallest rows first. -/
namespace Frontier
open Finset Filter CongruenceCovering
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
/-- If M is any exterior period, each retained label already lies in
the shared part of the row. This applies to every intermediate record. -/
theorem reduced {n : I → ℕ} (hn : ∀ i, 0 < n i) {T : Plan I} (ht : T.Valid)
    {d : ℕ} (hd : d ∣ spanOf n T.rows) {x : Entry I} (hx : x ∈ table n T d)
    {i : I} (hi : i ∈ T.rows) {M : ℕ} (hm : d ∣ M)
    (ho : ∀ j ∈ T.rows, j ≠ i → n j ∣ M) : x.lab i < (n i).gcd M := by
  induction T generalizing d x with
  | empty => simp [Plan.rows] at hi
  | one j =>
    rw [Plan.rows, mem_singleton] at hi
    subst j
    rw [table] at hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (prune_subset _ _ hx)
    simp only [Plan.rows, span_one] at hd
    exact lt_of_lt_of_le (List.mem_range.mp ha)
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (hn i)) (Nat.dvd_gcd hd hm))
  | fork L R hl hr =>
    rw [Plan.Valid] at ht
    rw [Plan.rows] at hi ho
    rw [table] at hx
    obtain ⟨a, ha, hb'⟩ := List.mem_flatMap.mp (prune_subset _ _ hx)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
    change stitch L.rows a.lab b.lab i < _
    rcases mem_union.mp hi with hi|hi
    · have hq : spanOf n R.rows ∣ M :=
        Finset.lcm_dvd fun j hj => ho j (mem_union_right _ hj)
          (fun he => disjoint_left.mp ht.2.2 hi (he ▸ hj))
      rw [stitch,ite_eq_left hi]
      exact hl ht.1 (Nat.gcd_dvd_left _ _) ha hi
        ((Nat.gcd_dvd_right _ _).trans (Nat.lcm_dvd ((Nat.gcd_dvd_right _ _).trans hq) hm))
        (fun j hj => ho j (mem_union_left _ hj))
    · have hp : spanOf n L.rows ∣ M :=
        Finset.lcm_dvd fun j hj => ho j (mem_union_left _ hj)
          (fun he => disjoint_left.mp ht.2.2 (he ▸ hj) hi)
      rw [stitch,ite_eq_right (fun h => disjoint_left.mp ht.2.2 h hi)]
      exact hr ht.2.1 (Nat.gcd_dvd_left _ _) hb hi
        ((Nat.gcd_dvd_right _ _).trans (Nat.lcm_dvd ((Nat.gcd_dvd_left _ _).trans hp) hm))
        (fun j hj => ho j (mem_union_right _ hj))

omit [Fintype I] in
theorem witness_reduced {n : I → ℕ} (hn : ∀ i, 0 < n i) {T : Plan I} (ht : T.Valid)
    {i : I} (hi : i ∈ T.rows) :
    witness n T i < (n i).gcd (spanOf n (T.rows.erase i)) := by
  obtain ⟨x,hx,_⟩ := complete hn T (one_dvd _) (fun _ => 0)
  rw [witness,is_winner hx]
  exact reduced hn ht (one_dvd _) hx hi (one_dvd _)
    (fun j hj h => dvd_lcm (mem_erase.mpr ⟨h,hj⟩))

def chosen (n : I → ℕ) (T : Plan I) : I → ℤ :=
  fun i => (witness n T i : ℤ)

noncomputable def value (n : I → ℕ) (T : Plan I) : ℝ :=
  ((period n - holes n T : ℕ) : ℝ) / period n

theorem certificate {n : I → ℕ} (hn : ∀ i, 0 < n i) {T : Plan I}
    (hv : T.Valid) (hall : T.rows = univ) :
    count n (chosen n T) = period n - holes n T ∧
    ∀ a : I → ℤ, count n a ≤ period n - holes n T := by
  obtain ⟨hl,hu⟩ := root_optimal hn T hv
  rw [hall] at hl hu
  constructor
  · have h := lift_complement n (witness n T)
    rw [hl] at h
    exact Nat.eq_sub_of_add_eq h
  · intro a
    have h := tally_complement (reduce_iff hn a)
    have hh := hu (reduce n a)
    omega

theorem attained {n : I → ℕ} (hn : ∀ i, 0 < n i) {T : Plan I}
    (hv : T.Valid) (hall : T.rows = univ) :
    HasNatDensity {x : ℕ | Covered n (chosen n T) x} (value n T) ∧
    ∀ a : I → ℤ, dens n a ≤ value n T := by
  obtain ⟨h,hh⟩ := certificate hn hv hall
  constructor
  · rw [value, ← h]
    exact limits hn _
  · intro a
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hh a)) (Nat.cast_nonneg _)

theorem greatest {n : I → ℕ} (hn : ∀ i, 0 < n i) {T : Plan I}
    (hv : T.Valid) (hall : T.rows = univ) :
    IsGreatest {δ : ℝ | ∃ a : I → ℤ,
      HasNatDensity {x : ℕ | Covered n a x} δ} (value n T) := by
  obtain ⟨h,hh⟩ := attained hn hv hall
  refine ⟨⟨chosen n T, h⟩, ?_⟩
  rintro δ ⟨a, ha⟩
  rw [← tendsto_nhds_unique (limits hn a) ha]
  exact hh a

theorem order_independent {n : I → ℕ} (hn : ∀ i, 0 < n i) {S T : Plan I}
    (hs : S.Valid) (hS : S.rows = univ) (ht : T.Valid) (hT : T.rows = univ) :
    holes n S = holes n T := by
  have ha := root_optimal hn S hs
  have hb := root_optimal hn T ht
  rw [hS] at ha
  rw [hT] at hb
  exact le_antisymm ((ha.2 _).trans_eq hb.1) ((hb.2 _).trans_eq ha.1)

def canonical (A : Finset ℕ) : Plan ↥A :=
  Plan.ofList ((univ : Finset ↥A).sort (· ≥ ·))

theorem canonical_valid (A : Finset ℕ) : (canonical A).Valid :=
  Plan.ofList_valid _ (sort_nodup _ _)

theorem canonical_rows (A : Finset ℕ) : (canonical A).rows = univ := by
  rw [canonical, Plan.ofList_rows, sort_toFinset]

end Frontier

namespace Erdos278
open CongruenceCovering Frontier

/-- Arithmetic answer independent of the extremum predicate. -/
noncomputable def erdos_278.parts.i.answer (A : Finset ℕ) : ℝ :=
  value (fun n : ↥A => n.val) (canonical A)

/-- A computed integer representative per member. -/
def residues (A : Finset ℕ) : ↥A → ℤ := chosen (fun n : ↥A => n.val) (canonical A)

theorem residues_reduced (A : Finset ℕ) (hA : ∀ n ∈ A, 0 < n) (i : ↥A) :
    0 ≤ residues A i ∧ residues A i <
      ((i.val.gcd (spanOf (fun n : ↥A => n.val) (Finset.univ.erase i)) : ℕ) : ℤ) := by
  have he := witness_reduced (n := fun n : ↥A => n.val)
    (fun i => hA i.val i.property) (canonical_valid A)
    (i := i) (by rw [canonical_rows]; exact Finset.mem_univ _)
  rw [canonical_rows] at he
  exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr he⟩

theorem erdos_278_witness (A : Finset ℕ) (hA : ∀ n ∈ A, 0 < n) :
    HasNatDensity {x : ℕ | Covered (fun n : ↥A => n.val) (residues A) x}
      (erdos_278.parts.i.answer A) :=
  (attained (n := fun n : ↥A => n.val) (fun i => hA i.val i.property)
    (canonical_valid A) (canonical_rows A)).1

-- The following statement is from Formal Conjectures. See NOTICE and the bridge.
theorem erdos_278.parts.i (A : Finset ℕ) (hA : ∀ n ∈ A, 0 < n) :
    IsGreatest {δ : ℝ | ∃ a : ↥A → ℤ,
      HasNatDensity {x : ℕ | Covered (fun n : ↥A => n.val) a x} δ}
      (erdos_278.parts.i.answer A) := by
  exact greatest (n := fun n : ↥A => n.val) (fun i => hA i.val i.property)
    (canonical_valid A) (canonical_rows A)

end Erdos278

-- Frontier.Observe
/-!
Sharpness of the arithmetic state. All tests are actual choices of one
residue for each of the prescribed exterior rows.
-/
namespace Frontier
open Finset
open scoped Classical
noncomputable section
variable {I : Type*}

def observe (n : I → ℕ) (s : Finset I) (q : ℕ) (F : Vector) (b : I → ℕ) :=
  ∑ x ∈ range q, if avoids n s b x then F x else 0

def isolate (n : I → ℕ) (s : Finset I) (q : ℕ) (F : Vector) (z : ℕ) :=
  ∑ x ∈ range q, if ∀ i ∈ s, x % n i = z % n i then F x else 0

theorem scalar_dot {d : ℕ} (hd : 0 < d) (p : ℕ) (v w : Vector) :
    (∑ z ∈ range d, v (z % d) * project p d w (z % d)) =
      ∑ x ∈ range p, v (x % d) * w x := by
  calc
    _ = ∑ z ∈ range d, ∑ x ∈ range p, if x % d = z then v z * w x else 0 := by
      apply sum_congr rfl
      intro z hz
      rw [Nat.mod_eq_of_lt (mem_range.mp hz), project, mul_sum]
      apply sum_congr rfl
      intro x _
      split <;> simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_ite_eq, ite_eq_left (mem_range.mpr (Nat.mod_lt _ hd))]

variable [DecidableEq I]

theorem observe_glue {n : I → ℕ} (hn : ∀ i, 0 < n i) {s t : Finset I}
    (hst : Disjoint s t) (a b : I → ℕ) :
    let p := spanOf n s
    let q := spanOf n t
    let d := p.gcd q
    profile n (s ∪ t) 1 (stitch s a b) 0 =
      observe n t q (fun x => profile n s d a (x % d)) b := by
  dsimp only
  let p := spanOf n s
  let q := spanOf n t
  let d := p.gcd q
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (span_pos hn s)
  have he : middle p q 1 = d := Nat.lcm_one_right _
  have hl : p.gcd d = d := Nat.gcd_eq_right (Nat.gcd_dvd_left _ _)
  have hr : q.gcd d = d := Nat.gcd_eq_right (Nat.gcd_dvd_right _ _)
  rw [stitch_profile hn hst (one_dvd _)]
  change combine p q 1 (profile n s (p.gcd (middle p q 1)) a)
    (profile n t (q.gcd (middle p q 1)) b) 0 = _
  unfold combine
  simp only [he, hl, hr]
  rw [project]
  simp only [Nat.mod_one, ↓reduceIte]
  unfold profile observe
  rw [scalar_dot hd]
  apply sum_congr rfl
  intro x _
  by_cases hx : avoids n t b x <;> simp [free, hx]
  rfl

def pin (_n : I → ℕ) (i : I) (b : I → ℕ) (r : ℕ) := Function.update b i r

theorem avoid_pin {s : Finset I} {i : I} (hi : i ∉ s) (n b : I → ℕ) (r x : ℕ) :
    avoids n (insert i s) (pin n i b r) x ↔ x % n i ≠ r % n i ∧ avoids n s b x := by
  have he : ∀ j ∈ s, pin n i b r j = b j := by
    intro j hj
    exact Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) _ _
  unfold avoids
  rw [forall_mem_insert]
  simp only [show pin n i b r i = r from Function.update_self _ _ _]
  exact and_congr_right (fun _ => forall_congr' (fun j => forall_congr' (fun hj => by rw [he j hj])))

theorem skip_letter {k : ℕ} (hk : 0 < k) (x v : ℕ) :
    (∑ r ∈ range k, if x % k ≠ r % k then v else 0) = (k - 1) * v := by
  have h : (∑ r ∈ range k, if x % k ≠ r % k then v else 0) =
      ∑ r ∈ (range k).erase (x % k), v := by
    rw [← filter_ne']
    rw [sum_filter]
    apply sum_congr rfl
    intro r hr
    rw [Nat.mod_eq_of_lt (mem_range.mp hr)]
    exact if_congr ne_comm rfl rfl
  rw [h, sum_const, card_erase_of_mem (mem_range.mpr (Nat.mod_lt _ hk)), card_range, smul_eq_mul]

theorem sum_observe {s : Finset I} {i : I} (hi : i ∉ s)
    (n : I → ℕ) (h : 0 < n i) (q : ℕ) (F : Vector) (b : I → ℕ) :
    (∑ r ∈ range (n i), observe n (insert i s) q F (pin n i b r)) =
      (n i - 1) * observe n s q F b := by
  unfold observe
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases hx : avoids n s b x
  · simp only [avoid_pin hi, hx, and_true, ↓reduceIte]
    exact skip_letter h _ _
  · simp [avoid_pin hi, hx]

def focus (k z : ℕ) (F : Vector) : Vector :=
  fun x => if x % k = z % k then F x else 0

theorem split_observe {s : Finset I} {i : I} (hi : i ∉ s)
    (n : I → ℕ) (q z : ℕ) (F : Vector) (b : I → ℕ) :
    observe n (insert i s) q F (pin n i b z) + observe n s q (focus (n i) z F) b =
      observe n s q F b := by
  unfold observe
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases he : x % n i = z % n i <;> by_cases hx : avoids n s b x <;>
    simp [focus, avoid_pin hi, he, hx]

theorem isolate_step (n : I → ℕ) (s : Finset I) (i : I) (q z : ℕ) (F : Vector) :
    isolate n (insert i s) q F z = isolate n s q (focus (n i) z F) z := by
  unfold isolate
  apply sum_congr rfl
  intro x _
  simp only [forall_mem_insert]
  by_cases he : x % n i = z % n i <;> simp [he, focus]

theorem recover_tests {s : Finset I} {n : I → ℕ} (hn : ∀ i ∈ s, 1 < n i)
    {q : ℕ} {F G : Vector} (h : ∀ b, observe n s q F b = observe n s q G b) (z : ℕ) :
    isolate n s q F z = isolate n s q G z := by
  induction s using Finset.induction_on generalizing F G with
  | empty => simpa [isolate, observe, avoids] using h (fun _ => 0)
  | @insert i s hi ih =>
    have hi' := hn i (mem_insert_self _ _)
    have h₀ (b : I → ℕ) : observe n s q F b = observe n s q G b := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < n i - 1 by omega)
      rw [← sum_observe hi _ (by omega), ← sum_observe hi _ (by omega)]
      exact sum_congr rfl (fun _ _ => h _)
    rw [isolate_step, isolate_step n s i q z G]
    apply ih (fun j hj => hn j (mem_insert_of_mem hj))
    intro b
    apply Nat.add_left_cancel (n := observe n (insert i s) q F (pin n i b z))
    rw [split_observe hi, h₀, h, split_observe hi]

omit [DecidableEq I] in
theorem agree_lcm {n : I → ℕ} {s : Finset I} {x y : ℕ} :
    (∀ i ∈ s, x % n i = y % n i) ↔ x ≡ y [MOD spanOf n s] := by
  constructor
  · intro h
    rcases Nat.le_total x y with hxy|hyx
    · rw [Nat.modEq_iff_dvd' hxy]
      exact lcm_dvd fun i hi => (Nat.modEq_iff_dvd' hxy).mp (h i hi)
    · apply Nat.ModEq.symm
      rw [Nat.modEq_iff_dvd' hyx]
      exact lcm_dvd fun i hi => (Nat.modEq_iff_dvd' hyx).mp (h i hi).symm
  · intro h i hi
    exact h.of_dvd (dvd_lcm hi)

omit [DecidableEq I] in
theorem isolated {n : I → ℕ} {s : Finset I} {z : ℕ} (hz : z < spanOf n s) (F : Vector) :
    isolate n s (spanOf n s) F z = F z := by
  calc
    _ = ∑ x ∈ range (spanOf n s), if x = z then F x else 0 := by
      apply sum_congr rfl
      intro x hx
      exact if_congr (agree_lcm.trans
        ⟨fun h => h.eq_of_lt_of_lt (mem_range.mp hx) hz, fun h => h ▸ Nat.ModEq.refl _⟩) rfl rfl
    _ = F z := by rw [sum_ite_eq', ite_eq_left (mem_range.mpr hz)]

/-- No two vectors on a divisor of the exterior period have all the same responses,
unless a modulus one is present. The list of exterior moduli is fixed. -/
theorem tests_injective {t : Finset I} {n : I → ℕ} (hn : ∀ i ∈ t, 1 < n i)
    {d : ℕ} (hd : d ∣ spanOf n t) {F G : Vector}
    (h : ∀ b, observe n t (spanOf n t) (fun x => F (x % d)) b =
      observe n t (spanOf n t) (fun x => G (x % d)) b)
    {z : ℕ} (hz : z < d) : F z = G z := by
  have hp : 0 < spanOf n t :=
    Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i hi => by have := hn i hi; omega)
  have hz' := hz.trans_le (Nat.le_of_dvd hp hd)
  have hh := recover_tests hn h z
  rw [isolated hz', isolated hz'] at hh
  simpa only [Nat.mod_eq_of_lt hz] using hh

/-- Exact, two-way substitution in every placement of a *fixed* exterior. -/
theorem same_responses_iff {n : I → ℕ} (hn : ∀ i, 0 < n i) {s t : Finset I}
    (hst : Disjoint s t) (ht : ∀ i ∈ t, 1 < n i) (a a' : I → ℕ) :
    (∀ b, profile n (s ∪ t) 1 (stitch s a b) 0 =
          profile n (s ∪ t) 1 (stitch s a' b) 0) ↔
    profile n s ((spanOf n s).gcd (spanOf n t)) a =
    profile n s ((spanOf n s).gcd (spanOf n t)) a' := by
  simp only [observe_glue hn hst]
  constructor
  · intro h
    funext z
    by_cases hz : z < (spanOf n s).gcd (spanOf n t)
    · exact tests_injective ht (Nat.gcd_dvd_right _ _) h hz
    · have hp := Nat.gcd_pos_of_pos_left (spanOf n t) (span_pos hn s)
      unfold profile
      rw [project_out hp hz, project_out hp hz]
  · intro he b
    rw [he]

end
end Frontier

-- Frontier.Coordinates
/-! Simultaneous coordinates for all divisors of a period. A low digit
can be changed without disturbing any higher digits. In general using
the least representative modulo d in place of low does *not* work. -/

namespace Frontier
open Finset
noncomputable section

/-- Lift the low digits by zero extension separately at each prime. -/
def lowWitness (q d x : ℕ) : { k // ∀ p ∈ q.primeFactors,
    k ≡ x % (p ^ d.factorization p) [MOD p ^ q.factorization p] } :=
  (Nat.chineseRemainderOfFinset
    (fun p : ℕ => x % (p ^ d.factorization p))
    (fun p : ℕ => p ^ q.factorization p) q.primeFactors
    (fun _ hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (fun _ ha _ hb hab => Nat.Coprime.pow _ _
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
        (Nat.prime_of_mem_primeFactors hb)).mpr hab)))

def low (q d x : ℕ) := (lowWitness q d x).val

theorem low_spec {q p : ℕ} (d x : ℕ) (hp : p ∈ q.primeFactors) :
    low q d x ≡ x % (p ^ d.factorization p) [MOD p ^ q.factorization p] := by
  exact (lowWitness q d x).property p hp

theorem check_prime_power {a b n : ℕ}
    (h : ∀ p k : ℕ, Nat.Prime p → p ^ k ∣ n → a ≡ b [MOD p ^ k]) :
    a ≡ b [MOD n] := by
  rcases Nat.le_total a b with hab | hba
  · rw [Nat.modEq_iff_dvd' hab]
    exact (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
      (fun p k hp hd => (Nat.modEq_iff_dvd' hab).mp (h p k hp hd))
  · apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' hba]
    exact (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
      (fun p k hp hd => (Nat.modEq_iff_dvd' hba).mp (h p k hp hd).symm)

variable {q d n : ℕ}

theorem low_left (hq : 0 < q) (hd : d ∣ q) (x : ℕ) : low q d x ≡ x [MOD d] := by
  have hd0 := Nat.pos_of_dvd_of_pos hd hq
  apply check_prime_power
  intro p k hp hk
  by_cases hk' : k = 0
  · rw [hk', pow_zero]; exact Nat.modEq_one
  have hi := Nat.mem_primeFactors.mpr
    ⟨hp, (dvd_pow_self p hk').trans (hk.trans hd), hq.ne'⟩
  have h₁ := (hp.pow_dvd_iff_le_factorization hq.ne').mp (hk.trans hd)
  have h₂ := (hp.pow_dvd_iff_le_factorization hd0.ne').mp hk
  exact ((low_spec d x hi).of_dvd (pow_dvd_pow _ h₁)).trans
    ((Nat.mod_modEq _ _).of_dvd (pow_dvd_pow _ h₂))

theorem low_right (hq : 0 < q) (hd : 0 < d) (hn : n ∣ q)
    {x y : ℕ} (h : x ≡ y [MOD n.gcd d]) : low q d x ≡ low q d y [MOD n] := by
  apply check_prime_power
  intro p k hp hk
  by_cases hk' : k = 0
  · rw [hk', pow_zero]; exact Nat.modEq_one
  have hi := Nat.mem_primeFactors.mpr
    ⟨hp, (dvd_pow_self p hk').trans (hk.trans hn), hq.ne'⟩
  have h₁ := (hp.pow_dvd_iff_le_factorization hq.ne').mp (hk.trans hn)
  refine ((low_spec d x hi).of_dvd (pow_dvd_pow _ h₁)).trans
    (Nat.ModEq.trans ?_ ((low_spec d y hi).of_dvd (pow_dvd_pow _ h₁)).symm)
  rcases Nat.le_total k (d.factorization p) with hl | hr
  · have hm := h.of_dvd (Nat.dvd_gcd hk ((hp.pow_dvd_iff_le_factorization hd.ne').mpr hl))
    exact ((Nat.mod_modEq _ _).of_dvd (pow_dvd_pow _ hl)).trans
      (hm.trans ((Nat.mod_modEq _ _).of_dvd (pow_dvd_pow _ hl)).symm)
  · have hm : x % (p ^ d.factorization p) = y % (p ^ d.factorization p) :=
      h.of_dvd (Nat.dvd_gcd ((pow_dvd_pow _ hr).trans hk)
        ((hp.pow_dvd_iff_le_factorization hd.ne').mpr le_rfl))
    rw [hm]

def pack (q d y z : ℕ) := (low q d y + d * z) % q

theorem pack_left (hq : 0 < q) (hd : d ∣ q) (y z : ℕ) : pack q d y z ≡ y [MOD d] := by
  unfold pack Nat.ModEq
  rw [Nat.mod_mod_of_dvd _ hd, Nat.add_mul_mod_self_left]
  exact low_left hq hd _

theorem scale_mod {s t : ℕ} (h : s ≡ t [MOD n / n.gcd d]) :
    d * s ≡ d * t [MOD n] := by
  have he : n ∣ d * (n / n.gcd d) := by
    conv_lhs => rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left n d)]
    exact mul_dvd_mul_right (Nat.gcd_dvd_right n d) _
  exact (h.mul_left' _).of_dvd he

theorem pack_iff (hq : 0 < q) (hd : d ∣ q) (hn : n ∣ q) (x y s t : ℕ) :
    pack q d x s ≡ pack q d y t [MOD n] ↔
      x ≡ y [MOD n.gcd d] ∧ s ≡ t [MOD n / n.gcd d] := by
  constructor
  · intro h
    have hg : x ≡ y [MOD n.gcd d] :=
      ((pack_left hq hd _ s).symm.of_dvd (Nat.gcd_dvd_right n d)).trans
        ((h.of_dvd (Nat.gcd_dvd_left n d)).trans
          ((pack_left hq hd _ t).of_dvd (Nat.gcd_dvd_right _ _)))
    have hh := low_right hq (Nat.pos_of_dvd_of_pos hd hq) hn hg
    unfold pack Nat.ModEq at h
    rw [Nat.mod_mod_of_dvd _ hn, Nat.mod_mod_of_dvd _ hn] at h
    exact ⟨hg, (hh.add_left_cancel h).cancel_left_div_gcd (Nat.pos_of_dvd_of_pos hn hq)⟩
  · rintro ⟨hx,hs⟩
    unfold pack Nat.ModEq
    rw [Nat.mod_mod_of_dvd _ hn, Nat.mod_mod_of_dvd _ hn]
    exact (low_right hq (Nat.pos_of_dvd_of_pos hd hq) hn hx).add (scale_mod hs)

def packPair (q d : ℕ) (a : ℕ × ℕ) := pack q d a.1 a.2

theorem pack_bij (hq : 0 < q) (hd : d ∣ q) :
    Set.BijOn (packPair q d) (↑(range d ×ˢ range (q/d))) (↑(range q)) := by
  have hto : Set.MapsTo (packPair q d) (↑(range d ×ˢ range (q/d))) (↑(range q)) :=
    fun a _ => mem_range.mpr (Nat.mod_lt _ hq)
  have hi : Set.InjOn (packPair q d) (↑(range d ×ˢ range (q/d))) := by
    rintro ⟨x,s⟩ hx ⟨y,t⟩ hy he
    have hh := (pack_iff hq hd (dvd_refl q) x y s t).mp (congrArg (· % q) he)
    rw [Nat.gcd_eq_right hd] at hh
    simp only [mem_coe, mem_product, mem_range] at hx hy
    exact Prod.ext (hh.1.eq_of_lt_of_lt hx.1 hy.1) (hh.2.eq_of_lt_of_lt hx.2 hy.2)
  exact ⟨hto, hi, surjOn_of_injOn_of_card_le _ hto hi (by simp [Nat.mul_div_cancel' hd])⟩

theorem pack_repr (hq : 0 < q) (hd : d ∣ q) (x : ℕ) :
    ∃ z, z < q / d ∧ pack q d (x % d) z = x % q := by
  obtain ⟨⟨y,z⟩, hy, hx⟩ := (pack_bij hq hd).2.2 (mem_range.mpr (Nat.mod_lt x hq))
  simp only [mem_coe, mem_product, mem_range] at hy
  change pack q d y z = x % q at hx
  have he := pack_left hq hd y z
  unfold Nat.ModEq at he
  rw [hx, Nat.mod_mod_of_dvd _ hd, Nat.mod_eq_of_lt hy.1] at he
  exact ⟨z,hy.2,by rw [he, hx]⟩

theorem pack_sum (hq : 0 < q) (hd : d ∣ q) (F : ℕ → ℕ) :
    ∑ x ∈ range q, F x =
      ∑ z ∈ range (q / d), ∑ y ∈ range d, F (pack q d y z) := by
  rw [sum_comm (s := range (q / d)), ← sum_product']
  have he := pack_bij hq hd
  exact (sum_nbij _ (fun a ha => he.1 ha) he.2.1 he.2.2 (fun _ _ => rfl)).symm

end
end Frontier

-- Frontier.Align
/-! The equal-residue inequality by compression of one prime digit at a
time. This proves the numerical part of the Rogers/Simpson theorem
needed here. All rows retain their indices, even after division. -/
namespace Frontier
open Finset CongruenceCovering
open scoped Classical
noncomputable section

variable {I : Type*}

def rest (n : I → ℕ) (d : ℕ) (i : I) := n i / (n i).gcd d

def slice (n : I → ℕ) (s : Finset I) (d : ℕ) (a : I → ℕ) (x : ℕ) :=
  s.filter (fun i => x ≡ a i [MOD (n i).gcd d])

theorem rest_dvd {n d q : ℕ} (hd : d ∣ q) (hn : n ∣ q) :
    n / n.gcd d ∣ q / d := by
  rw [Nat.dvd_div_iff_mul_dvd hd, ← Nat.mul_div_assoc _ (Nat.gcd_dvd_left n d),
    Nat.mul_comm, ← Nat.lcm_eq_mul_div]
  exact Nat.lcm_dvd hn hd

def hit (n : I → ℕ) (s : Finset I) (a : I → ℕ) (x : ℕ) :=
  if ∃ i ∈ s, x ≡ a i [MOD n i] then 1 else 0

def coveredSum (q : ℕ) (n : I → ℕ) (s : Finset I) (a : I → ℕ) :=
  ∑ x ∈ range q, hit n s a x

theorem packed_hits {n : I → ℕ} {s : Finset I} {d q : ℕ} (hq : 0 < q)
    (hd : d ∣ q) (hn : ∀ i ∈ s, n i ∣ q) (a b c : I → ℕ)
    (h : ∀ i, pack q d (b i) (c i) = a i % q) (x z : ℕ) :
    hit n s a (pack q d x z) =
    hit (rest n d) (slice n s d b x) c z := by
  unfold hit slice rest
  apply if_congr _ rfl rfl
  simp only [mem_filter, and_assoc]
  refine exists_congr fun i => and_congr_right (fun hi => ?_)
  have he : pack q d (b i) (c i) ≡ a i [MOD n i] := by
    rw [h]
    exact (Nat.mod_modEq _ _).of_dvd (hn i hi)
  rw [show pack q d x z ≡ a i [MOD n i] ↔ pack q d x z ≡ pack q d (b i) (c i) [MOD n i]
    from ⟨fun h' => h'.trans he.symm, fun h' => h'.trans he⟩, pack_iff hq hd (hn i hi)]

theorem compressed_digit {n m : I → ℕ} (s : Finset I) {p : ℕ} (hp : Nat.Prime p)
    (a b : I → ℕ) {c : ℕ} (hc : c < p) (z : ℕ) :
    (∑ x ∈ range p, hit m (slice n s p (fun _ => c) x) b z) ≤
      ∑ x ∈ range p, hit m (slice n s p a x) b z := by
  by_cases hall : ∃ i ∈ s, (n i).gcd p = 1 ∧ z ≡ b i [MOD m i]
  · obtain ⟨i,hi,he,hz⟩ := hall
    apply sum_le_sum
    intro x _
    have ht : ∃ j ∈ slice n s p a x, z ≡ b j [MOD m j] :=
      ⟨i, mem_filter.mpr ⟨hi, by rw [he]; exact Nat.modEq_one⟩, hz⟩
    rw [hit, hit, ite_eq_left ht]
    split <;> decide
  · rw [sum_eq_single_of_mem c (mem_range.mpr hc)]
    · unfold hit
      split
      · next h =>
        obtain ⟨i,hi,hz⟩ := h
        have hmem : a i % p ∈ range p := mem_range.mpr (Nat.mod_lt _ hp.pos)
        apply le_trans _ (single_le_sum (f := fun x =>
          if ∃ j ∈ slice n s p a x, z ≡ b j [MOD m j] then 1 else 0)
          (fun _ _ => Nat.zero_le _) hmem)
        have ht : ∃ j ∈ slice n s p a (a i % p), z ≡ b j [MOD m j] :=
          ⟨i, mem_filter.mpr ⟨(mem_filter.mp hi).1,
            (Nat.mod_modEq _ _).of_dvd (Nat.gcd_dvd_right _ _)⟩, hz⟩
        exact (ite_eq_left ht).symm.le
      · exact Nat.zero_le _
    · intro x hx hxc
      apply ite_eq_right
      rintro ⟨i,hi,hz⟩
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right (n i) p) with hl | hr
      · exact hall ⟨i,hi,hl,hz⟩
      · rw [hr] at he
        exact hxc (he.eq_of_lt_of_lt (mem_range.mp hx) hc)

theorem aligned_sum (q : ℕ) (hq : 0 < q) (n : I → ℕ) (s : Finset I)
    (hn : ∀ i ∈ s, n i ∣ q) (a : I → ℕ) (c : ℕ) :
    coveredSum q n s (fun _ => c) ≤ coveredSum q n s a := by
  induction q using Nat.strong_induction_on generalizing s n a c
  · rename_i q ih
    by_cases hq1 : q = 1
    · have h (i : I) (hi : i ∈ s) : n i = 1 := Nat.dvd_one.mp (hq1 ▸ hn i hi)
      apply sum_le_sum
      intro x _
      apply le_of_eq
      unfold hit
      apply if_congr _ rfl rfl
      exact exists_congr fun i => and_congr_right (fun hi => by rw [h i hi]; simp [Nat.modEq_one])
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hq1
    have hm := Nat.div_pos (Nat.le_of_dvd hq hd) hp.pos
    obtain ⟨w,_,hw⟩ := pack_repr hq hd c
    choose b _ hb using fun i => pack_repr hq hd (a i)
    let u : I → ℕ := fun _ => c % p
    let v : I → ℕ := fun i => a i % p
    let m := rest n p
    unfold coveredSum
    rw [pack_sum hq hd, pack_sum hq hd]
    simp only [packed_hits hq hd hn (fun _ => c) u (fun _ => w) (fun _ => hw),
      packed_hits hq hd hn a v b hb]
    apply le_trans (b := ∑ z ∈ range (q / p), ∑ x ∈ range p,
      hit m (slice n s p u x) b z)
    · rw [sum_comm, sum_comm (s := range (q / p))]
      apply sum_le_sum
      intro x _
      exact ih _ (Nat.div_lt_self hq hp.one_lt) hm m _ (fun i hi =>
        rest_dvd hd (hn i (mem_filter.mp hi).1)) b w
    · exact sum_le_sum fun z _ => compressed_digit s hp v b (Nat.mod_lt c hp.pos) z

variable [Fintype I]

def repInt (q : ℕ) (x : ℤ) := (x % (q : ℤ)).toNat

theorem count_sum {n : I → ℕ} (hn : ∀ i, 0 < n i) (a : I → ℤ) :
    count n a = coveredSum (period n) n univ (fun i => repInt (period n) (a i)) := by
  have hp : 0 < period n := span_pos hn univ
  unfold count tally coveredSum
  rw [card_filter]
  apply sum_congr rfl
  intro x _
  unfold hit
  apply if_congr _ rfl rfl
  simp only [Covered, mem_univ, true_and, ← Int.natCast_modEq_iff]
  apply exists_congr
  intro i
  have hd : (n i : ℤ) ∣ (period n : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_lcm (mem_univ i))
  have he : (repInt (period n) (a i) : ℤ) ≡ a i [ZMOD n i] := by
    rw [repInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hp.ne'))]
    exact (Int.mod_modEq _ _).of_dvd hd
  exact ⟨fun h => h.trans he.symm, fun h => h.trans he⟩

theorem common_le {n : I → ℕ} (hn : ∀ i, 0 < n i) (a : I → ℤ) (c : ℤ) :
    dens n (fun _ => c) ≤ dens n a := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  rw [count_sum hn, count_sum hn]
  exact aligned_sum _ (span_pos hn univ) n _ (fun _ hi => dvd_lcm hi) _ _

end
end Frontier

-- Frontier.Minimum
/-! Completing the equal-residue theorem with an explicit inclusion-exclusion sum. -/
namespace Frontier
open Finset CongruenceCovering
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I]

def zeros (n : I → ℕ) (i : I) := (range (period n)).filter fun x => x % n i = 0

theorem zeros_count (n : I → ℕ) :
    count n 0 = (univ.biUnion (zeros n)).card := by
  unfold count tally
  congr 1
  ext x
  rw [mem_filter, mem_biUnion]
  have h (i : I) : (x : ℤ) ≡ 0 [ZMOD n i] ↔ x % n i = 0 := by
    simpa [Nat.ModEq] using (Int.natCast_modEq_iff (a := x) (b := 0) (n := n i))
  simp [Covered, h, zeros]

theorem sub_dvd (n : I → ℕ) (s : Finset I) : spanOf n s ∣ period n :=
  lcm_dvd fun i _ => dvd_lcm (mem_univ i)

theorem aligned_intersection {n : I → ℕ} (hn : ∀ i, 0 < n i) (s : Finset I)
    (hs : s.Nonempty) :
    (s.inf' hs (zeros n)).card = period n / spanOf n s := by
  have he : s.inf' hs (zeros n) =
      (range (period n)).filter fun x => x % spanOf n s = 0 := by
    ext x
    rw [mem_inf', mem_filter]
    have hh : (∀ i ∈ s, x % n i = 0) ↔ x % spanOf n s = 0 := by
      simpa only [Nat.ModEq, Nat.zero_mod] using
        (agree_lcm (n := n) (s := s) (x := x) (y := 0))
    rw [← hh]
    constructor
    · intro h
      obtain ⟨i,hi⟩ := hs
      exact ⟨(mem_filter.mp (h i hi)).1, fun j hj => (mem_filter.mp (h j hj)).2⟩
    · rintro ⟨hx, h⟩ i hi
      exact mem_filter.mpr ⟨hx, h i hi⟩
  rw [he, card_filter]
  exact constant_project (sub_dvd n s) (span_pos hn s)

theorem aligned_formula {n : I → ℕ} (hn : ∀ i, 0 < n i) :
    dens n 0 = ∑ s ∈ (univ : Finset I).powerset.filter (·.Nonempty),
      (-1 : ℝ) ^ (s.card + 1) / ((s.lcm n : ℕ) : ℝ) := by
  let D := (univ : Finset I).powerset.filter (·.Nonempty)
  have he : (count n 0 : ℤ) =
      ∑ s ∈ D, (-1 : ℤ) ^ (s.card + 1) * (↑(period n / spanOf n s) : ℤ) := by
    rw [zeros_count, inclusion_exclusion_card_biUnion, ← sum_coe_sort D]
    apply sum_congr rfl
    intro s _
    rw [aligned_intersection hn]
  have he' := congrArg (Int.cast : ℤ → ℝ) he
  simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one] at he'
  rw [dens, he', div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro s _
  have hp : (period n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (span_pos hn univ).ne'
  have hs : (spanOf n s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (span_pos hn s).ne'
  have hh : (↑(period n / spanOf n s) : ℝ) * (spanOf n s : ℝ) = period n := by
    exact_mod_cast Nat.div_mul_cancel (sub_dvd n s)
  change (-1 : ℝ) ^ (s.card + 1) * ↑(period n / spanOf n s) * (period n : ℝ)⁻¹ =
    (-1 : ℝ) ^ (s.card + 1) / (spanOf n s : ℝ)
  rw [← div_eq_mul_inv, div_eq_div_iff hp hs]
  rw [mul_assoc, hh]

end
end Frontier

namespace Erdos278
open CongruenceCovering
variable {ι : Type*} [Fintype ι]

-- Statement from Formal Conjectures, Apache 2.0. See NOTICE.
theorem erdos_278_min (n : ι → ℕ) (hn : ∀ i, 0 < n i) :
    ∃ δ : (ι → ℤ) → ℝ,
      (∀ a, HasNatDensity {x : ℕ | Covered n a x} (δ a)) ∧
      (∀ a, δ 0 ≤ δ a) ∧
      (∀ c : ℤ, δ (fun _ => c) = δ 0) ∧
      δ 0 = ∑ t ∈ (Finset.univ : Finset ι).powerset.filter (·.Nonempty),
        (-1 : ℝ) ^ (t.card + 1) / ((t.lcm n : ℕ) : ℝ) := by
  refine ⟨Frontier.dens n, Frontier.limits hn, ?_, ?_, Frontier.aligned_formula hn⟩
  · exact fun a => Frontier.common_le hn a 0
  · exact fun c => le_antisymm (Frontier.common_le hn 0 c) (Frontier.common_le hn _ 0)

end Erdos278

-- Interface, excerpt for the two questions
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
-- Adapted. Extracted propositions, no reference proofs.

namespace FCQuestion

open Filter Topology

variable {ι : Type*} [Fintype ι]

/-- `x` is covered by the system of congruences `x ≡ a i (mod n i)`. -/
def Covered (n : ι → ℕ) (a : ι → ℤ) (x : ℤ) : Prop := ∃ i, x ≡ a i [ZMOD n i]

open Classical in
/-- A set `s ⊆ ℕ` has natural density `δ`. -/
def HasNatDensity (s : Set ℕ) (δ : ℝ) : Prop :=
  Tendsto (fun N : ℕ => (((Finset.range N).filter (· ∈ s)).card : ℝ) / N) atTop (𝓝 δ)


universe u
def AnswerType : Type := ∀ (A : Finset ℕ),
ℝ
def Maximum (f : AnswerType) : Prop := ∀ (A : Finset ℕ) (hA : ∀ n ∈ A, 0 < n),
    IsGreatest {δ : ℝ | ∃ a : ↥A → ℤ,
      HasNatDensity {x : ℕ | Covered (fun n : ↥A => n.val) a x} δ}
      (f A)
def Minimum : Prop := ∀ {ι : Type u} [Fintype ι],
  ∀ (n : ι → ℕ) (hn : ∀ i, 0 < n i),
    ∃ δ : (ι → ℤ) → ℝ,
      (∀ a, HasNatDensity {x : ℕ | Covered n a x} (δ a)) ∧
      (∀ a, δ 0 ≤ δ a) ∧
      (∀ c : ℤ, δ (fun _ => c) = δ 0) ∧
      δ 0 = ∑ t ∈ (Finset.univ : Finset ι).powerset.filter (·.Nonempty),
        (-1 : ℝ) ^ (t.card + 1) / ((t.lcm n : ℕ) : ℝ)

theorem candidate_covered : @Covered.{u} = @CongruenceCovering.Covered.{u} := rfl
theorem candidate_density : @HasNatDensity = @CongruenceCovering.HasNatDensity := rfl
theorem candidate_answer : AnswerType = type_of% @Erdos278.erdos_278.parts.i.answer := rfl
theorem candidate_maximum : Maximum Erdos278.erdos_278.parts.i.answer =
    type_of% @Erdos278.erdos_278.parts.i := rfl
theorem candidate_minimum : Minimum.{u} = type_of% @Erdos278.erdos_278_min.{u} := rfl

theorem formula (A : Finset ℕ) :
    Erdos278.erdos_278.parts.i.answer A =
      let n := fun i : ↥A => i.val
      let L := (Finset.univ : Finset ↥A).lcm n
      let t := Frontier.Plan.ofList ((Finset.univ : Finset ↥A).sort (· ≥ ·))
      ((L - Frontier.holes n t : ℕ) : ℝ) / L := rfl

theorem labels (A : Finset ℕ) :
    Erdos278.residues A =
      let t := Frontier.Plan.ofList ((Finset.univ : Finset ↥A).sort (· ≥ ·))
      fun i : ↥A => (Frontier.witness (fun j : ↥A => j.val) t i : ℤ) := rfl

end FCQuestion

#print axioms Frontier.certificate
#print axioms Erdos278.erdos_278.parts.i.answer
#print axioms Erdos278.residues
#print axioms Erdos278.residues_reduced
#print axioms Erdos278.erdos_278_witness
#print axioms Erdos278.erdos_278.parts.i
#print axioms Erdos278.erdos_278_min
#print axioms FCQuestion.candidate_maximum
#print axioms FCQuestion.candidate_minimum
#print axioms FCQuestion.formula
#print axioms FCQuestion.labels
