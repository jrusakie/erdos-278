import Frontier.Layer.Conflict

/-! No absolute error bound on the layer relaxation even for three
distinct rows. The example uses no distribution of primes. -/
namespace Frontier.Layer
open Finset Barrier
variable {p q r m : ℕ}

theorem independent (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r) :
    Independent {p,q,r} := by
  constructor
  · simp [hp,hq,hr]
  · intro i hi j hj
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      exact fun he => by first | contradiction | assumption | exact Nat.Coprime.symm (by assumption)

theorem successive {a b k : ℕ} (h : a*k = b+1) : a.Coprime b := by
  have hh := Nat.dvd_sub ((Nat.gcd_dvd_left a b).trans (Nat.dvd_mul_right a k))
    (Nat.gcd_dvd_right a b)
  rw [h,show b+1-b=1 by omega] at hh
  exact Nat.dvd_one.mp hh

theorem affine (b k : ℕ) : (b*k+1).Coprime b := by
  let a := b*k+1
  have hh := Nat.dvd_sub (Nat.gcd_dvd_left a b)
    ((Nat.gcd_dvd_right a b).trans (Nat.dvd_mul_right _ k))
  rw [show a - b*k = 1 by unfold a; omega] at hh
  exact Nat.dvd_one.mp hh

theorem series (hm : 1 < m) : System (2*m+1) (4*m+1) m := by
  have hpq : (2*m+1).Coprime (4*m+1) := successive (k := 2) (by omega)
  refine ⟨by omega,by omega,hm,by omega,by omega,?_,?_⟩
  · apply independent (by omega) (by omega) (by omega) hpq
    · simpa only [mul_one] using affine (2*m) 1
    · simpa only [show 2*m*2=4*m by omega] using affine (2*m) 2
  · apply independent (by omega) (by omega) (by decide) hpq (affine 2 m)
    simpa only [show 2*(2*m)=4*m by omega] using affine 2 (2*m)

theorem unbounded (hm : 1 < m) :
    let p := 2*m+1
    let q := 4*m+1
    System p q m ∧
    MinimumHoles row {p,q,2*m} (independent_cost p q m + (2*m-2)) := by
  have h := series hm
  have h' := (Layer.exact h).2.2
  rw [min_eq_right (by omega : 2*m ≤ 2*m+1)] at h'
  exact ⟨h,h'⟩

theorem first_example :
    System 3 5 7 ∧ independent_cost 3 5 7 = 295 ∧ MinimumHoles row {3,5,14} 296 := by
  have h : System 3 5 7 := by
    refine ⟨by decide,by decide,by decide,by decide,by decide,?_,?_⟩ <;>
      exact independent (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨h,by decide +kernel,(Layer.exact h).2.2⟩

end Frontier.Layer
