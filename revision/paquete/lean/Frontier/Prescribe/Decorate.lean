import Frontier.Orbit.Capacity

/-! Give each original row one new prime. This changes neither pair
gcds nor the set of possible meeting patterns. -/
namespace Frontier.Prescribe
open Finset Orbit Menu
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {n p : I → ℕ} {d : ℕ}

def added (n p : I → ℕ) (i : I) := n i * p i
def rows (n p : I → ℕ) := univ.image (added n p)

structure Tags (n p : I → ℕ) : Prop where
  pos : ∀ i, 0 < n i
  prime : ∀ i, (p i).Prime
  large : ∀ i, spanOf n univ < p i
  inj : Function.Injective p

theorem choose_primes (I : Type) [Fintype I] (k : ℕ) :
    ∃ p : I → ℕ, (∀ i, (p i).Prime) ∧ (∀ i, k < p i) ∧ Function.Injective p := by
  let e := Fintype.equivFin I
  let p := fun i => Nat.nth Nat.Prime (k+1+(e i).val)
  refine ⟨p,fun _ => Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _,?_,?_⟩
  · intro i
    exact (Nat.le_add_right (k+1) _).trans
      ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le _)
  intro i j he
  exact e.injective (Fin.ext (Nat.add_left_cancel
    ((Nat.nth_injective Nat.infinite_setOfPred_prime) he)))

theorem available (hn : ∀ i, 0 < n i) : ∃ p, Tags n p := by
  obtain ⟨p,hp,hl,hi⟩ := choose_primes I (spanOf n univ)
  exact ⟨p,hn,hp,hl,hi⟩

namespace Tags

variable (h : Tags n p)
include h

theorem fresh (i : I) : (p i).Coprime (spanOf n univ) :=
  (h.prime i).coprime_iff_not_dvd.mpr fun hd =>
    (h.large i).not_ge (Nat.le_of_dvd (span_pos h.pos _) hd)

theorem low (i : I) : (added n p i).gcd (spanOf n univ) = n i := by
  rw [added,(h.fresh i).gcd_mul_right_cancel]
  exact Nat.gcd_eq_left (dvd_lcm (mem_univ i))

theorem high (i : I) : added n p i / (added n p i).gcd (spanOf n univ) = p i := by
  rw [h.low,added,Nat.mul_div_cancel_left _ (h.pos _)]

theorem positive (i : I) : 0 < added n p i := Nat.mul_pos (h.pos _) (h.prime i).pos

theorem big (i : I) : Family.size (added n p i) = added n p i := max_eq_right (h.positive _)

theorem injective : Function.Injective (added n p) := by
  intro i j he
  apply h.inj
  rw [← h.high i,← h.high j,he]

theorem gcd {i j : I} (he : i ≠ j) :
    (added n p i).gcd (added n p j) = (n i).gcd (n j) := by
  have hc : (p i).Coprime (n j * p j) := Nat.Coprime.mul_right
    ((h.fresh i).of_dvd_right (dvd_lcm (mem_univ j)))
    ((Nat.coprime_primes (h.prime i) (h.prime j)).mpr (h.inj.ne he))
  have hr : (p j).Coprime (n i) := (h.fresh j).of_dvd_right (dvd_lcm (mem_univ i))
  rw [added,added,hc.gcd_mul_right_cancel,Nat.gcd_comm,hr.gcd_mul_right_cancel,Nat.gcd_comm]

theorem separate : Private Family.size (rows n p) (spanOf n univ) := by
  refine ⟨Family.positive,?_,?_,?_⟩
  · refine Finset.lcm_dvd fun i _ => ?_
    have hh : Family.size (added n p i) ∣ spanOf Family.size (rows n p) :=
      dvd_lcm (mem_image_of_mem _ (mem_univ i))
    rw [h.big] at hh
    exact (dvd_mul_right _ _).trans hh
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [rest,h.big,h.high]
    exact (h.prime i).one_lt
  intro x hx y hy he
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  rw [rest,rest,h.big,h.big,h.high,h.high]
  exact (Nat.coprime_primes (h.prime i) (h.prime j)).mpr (h.inj.ne (fun e => he (congrArg _ e)))

end Tags
end
end Frontier.Prescribe
