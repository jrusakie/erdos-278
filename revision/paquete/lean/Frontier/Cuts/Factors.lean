import Frontier.Cuts.Model
import Frontier.Scale.Interval

/-! A private prime per vertex and a shared large prime per nonedge.
Diagonal values of F are immaterial. -/
namespace Frontier.Cuts
open Finset Six Compact Peel
open scoped Classical
noncomputable section

variable {r N B : ℕ} {F : Fin r → Fin r → Prop} {n a b : Fin r → ℕ}
variable {i j k : Fin r} {e : Fin r × Fin r}
variable {q : Fin r × Fin r → ℕ} {u : ℕ}

def factors (F : Fin r → Fin r → Prop) (i : Fin r) :=
  univ.filter fun e : Fin r × Fin r =>
    e.1 ≤ e.2 ∧ (e.1 = i ∨ e.2 = i) ∧ (e.1 = e.2 ∨ ¬ F e.1 e.2)

def raw (F : Fin r → Fin r → Prop) (q : Fin r × Fin r → ℕ) (i : Fin r) :=
  ∏ e ∈ factors F i, q e

def seed (F : Fin r → Fin r → Prop) (q : Fin r × Fin r → ℕ) (i : Fin r) :=
  2 * raw F q i

theorem positive (hq : Scale.Supply u q) (i : Fin r) : 0 < seed F q i :=
  Nat.mul_pos (by decide) <| prod_pos fun e _ => (hq.prime e).pos

theorem distinct (hq : Scale.Supply u q) (F : Fin r → Fin r → Prop) :
    Function.Injective (seed F q) := by
  intro i j hh
  have he : raw F q i = raw F q j := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hh
  by_contra ht
  have hi : q (i,i) ∣ raw F q i := dvd_prod_of_mem _ (by simp [factors])
  rw [he] at hi
  have hc : Nat.Coprime (q (i,i)) (raw F q j) := by
    refine Nat.coprime_prod_right_iff.mpr fun e ha => ?_
    apply (Nat.coprime_primes (hq.prime _) (hq.prime _)).mpr
    apply hq.unique.ne
    rintro rfl
    simp [factors,ht] at ha
  exact (hq.prime _).ne_one (hc.eq_one_of_dvd hi)

theorem disjoint (hf : ∀ i j, F i j → F j i) (he : i ≠ j) (hg : F i j)
    (hi : e ∈ factors F i) (hj : e ∈ factors F j) : False := by
  obtain ⟨_,hi,ht⟩ := (mem_filter.mp hi).2
  obtain ⟨_,hj,_⟩ := (mem_filter.mp hj).2
  rcases hi with hi|hi <;> rcases hj with hj|hj
  · exact he (hi.symm.trans hj)
  · rw [hi,hj] at ht
    exact (ht.resolve_left he) hg
  · rw [hi,hj] at ht
    exact (ht.resolve_left he.symm) (hf _ _ hg)
  exact he (hi.symm.trans hj)

theorem adjacent (hq : Scale.Supply u q) (hf : ∀ i j, F i j → F j i)
    (he : i ≠ j) (hg : F i j) : (seed F q i).gcd (seed F q j) = 2 := by
  have hc : Nat.Coprime (raw F q i) (raw F q j) := by
    refine Nat.coprime_prod_left_iff.mpr fun e hi => Nat.coprime_prod_right_iff.mpr fun f hj => ?_
    apply (Nat.coprime_primes (hq.prime _) (hq.prime _)).mpr
    apply hq.unique.ne
    rintro rfl
    exact disjoint hf he hg hi hj
  rw [seed,seed,Nat.gcd_mul_left,hc.gcd_eq_one,mul_one]

theorem far (hq : Scale.Supply u q) (hu : 2*r ≤ 2^u) (hi : i ≤ j) (hg : ¬ F i j) :
    2*r < (seed F q i).gcd (seed F q j) := by
  have hl : q (i,j) ∣ seed F q i :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem _ (by simp [factors,hi,hg])) _
  have hr : q (i,j) ∣ seed F q j :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem _ (by simp [factors,hi,hg])) _
  exact (hu.trans_lt (hq.lower _)).trans_le <| Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left _ (positive hq i)) (Nat.dvd_gcd hl hr)

end
end Frontier.Cuts
