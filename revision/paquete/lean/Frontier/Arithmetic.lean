import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Prod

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
