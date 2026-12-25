import Frontier.Barrier.Rows
import Mathlib.Tactic.Ring

/-! Three twice-coprime rows. The third row is the only one
mentioning a chosen layer coordinate. -/
namespace Frontier.Layer
open Finset Barrier
variable {p q r m : ℕ}

def baseline (p q : ℕ) := (p-1)*q+p*(q-1)

theorem reduce (h : Independent {p,q,r}) (h₁ : p ≠ q) (h₂ : p ≠ r) (h₃ : q ≠ r)
    (a : ℕ → ℕ) :
    (clear row {p,q,r} a).card =
      ∑ z ∈ range 2, (if z = a p % 2 then p-1 else p) *
        ((if z = a q % 2 then q-1 else q) * (if z = a r % 2 then r-1 else r)) := by
  rw [clear_size,profile_total (by decide : 0 < 2)]
  apply sum_congr rfl
  intro z hz
  rw [factors h (by simp) _ (mem_range.mp hz),prod_insert (by simp [h₁,h₂]),
    prod_insert (by simp [h₃]),prod_singleton]

def penalty (p q r x y z : ℕ) :=
  if x = y then r + if y = z then p+q-1 else 0 else if x = z then q else p

theorem formula (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) {x y z : ℕ}
    (hx : x < 2) (hy : y < 2) (hz : z < 2) :
    (∑ i ∈ range 2, (if i = x then p-1 else p) *
        ((if i = y then q-1 else q) * (if i = z then r-1 else r))) + p*q =
      r * baseline p q + penalty p q r x y z := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show p ≠ 0 by omega)
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show q ≠ 0 by omega)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show r ≠ 0 by omega)
  rcases (show x=0 ∨ x=1 from by omega) with rfl|rfl <;>
    rcases (show y=0 ∨ y=1 from by omega) with rfl|rfl <;>
    rcases (show z=0 ∨ z=1 from by omega) with rfl|rfl <;>
    simp [sum_range_succ,baseline,penalty,show p+1+(q+1)-1=p+1+q by omega] <;> ring

theorem equation (h : Independent {p,q,r}) (h₁ : p ≠ q) (h₂ : p ≠ r) (h₃ : q ≠ r)
    (a : ℕ → ℕ) :
    (clear row {p,q,r} a).card + p*q = r * baseline p q + penalty p q r (a p%2) (a q%2) (a r%2) := by
  rw [reduce h h₁ h₂ h₃]
  exact formula (h.large _ (by simp)) (h.large _ (by simp)) (h.large _ (by simp))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

end Frontier.Layer
