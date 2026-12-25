import Frontier.Menu.Physical
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A positive profile of minimum coordinate product can never be
replaced without an equivalent profile. -/
namespace Frontier.Orbit
open Finset Relabel Menu
open scoped Classical
noncomputable section

theorem strict (s : Finset ℕ) {m : ℕ} (hm : 0 < m) (x : Vector)
    (hx : ∀ i ∈ s, 0 < x i) (hp : m^s.card ≤ ∏ i ∈ s, x i)
    (hh : (∑ i ∈ s, x i) ≤ s.card * m) : ∀ i ∈ s, x i = m := by
  let f (i : ℕ) := (x i : ℝ) / m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hd (i) (hi : i ∈ s) : 0 < f i :=
    div_pos (by exact_mod_cast hx i hi) hm'
  have hg : (1 : ℝ) ≤ ∏ i ∈ s, f i := by
    unfold f
    rw [prod_div_distrib,prod_const,one_le_div (pow_pos hm' s.card)]
    exact_mod_cast hp
  have hl := Real.log_nonneg hg
  rw [Real.log_prod (fun i hi => (hd i hi).ne')] at hl
  have hu : ∑ i ∈ s, (f i - 1) ≤ 0 := by
    unfold f
    simp_rw [div_eq_mul_inv]
    rw [sum_sub_distrib,← sum_mul,← div_eq_mul_inv,sum_const,nsmul_eq_mul,mul_one,sub_nonpos,div_le_iff₀ hm']
    exact_mod_cast hh
  intro i hi
  by_contra he
  have hn : f i ≠ 1 := fun hh => he (by
    have := (div_eq_one_iff_eq hm'.ne').mp hh
    exact_mod_cast this)
  have heq : ∑ i ∈ s, Real.log (f i) = ∑ i ∈ s, (f i - 1) :=
    le_antisymm (sum_le_sum fun j hj => Real.log_le_sub_one_of_pos (hd j hj)) (hu.trans hl)
  exact (Real.log_lt_sub_one_of_pos (hd i hi) hn).ne
    ((sum_eq_sum_iff_of_le fun j hj => Real.log_le_sub_one_of_pos (hd j hj)).mp heq i hi)

def volume (d : ℕ) (v : Vector) := ∏ x ∈ range d, v x
variable {d : ℕ} {u v : Vector} {A : Set Vector}

theorem positive (hv : 0 < volume d v) {x : ℕ} (hx : x ∈ range d) : 0 < v x :=
  Nat.pos_of_dvd_of_pos (dvd_prod_of_mem v hx) hv

theorem full (hv : 0 < volume d v) : live d v = range d :=
  filter_true_of_mem fun _ hx => (positive hv hx).ne'

theorem prices (hd : 0 < d) (hv : 0 < volume d v) (ha : ∀ u ∈ A, volume d v ≤ volume d u)
    (hc : PriceLe d A v) : ∃ u ∈ A, Equivalent d v u := by
  let w (i) := volume d v / v i
  have hu (u) (h : u ∈ A) := hv.trans_le (ha u h)
  obtain ⟨u,hn,f,hf,hs⟩ := Relabel.extract hd hc (fun u h => by
    rw [full hv,full (hu u h)]) w
  have hb := hf.1
  rw [full hv,full (hu u hn)] at hb
  rw [full hv] at hs
  have hw (i) (hi : i ∈ range d) : w i * v i = volume d v :=
    Nat.div_mul_cancel (dvd_prod_of_mem v hi)
  have hwp (i) (hi : i ∈ range d) : 0 < w i := Nat.pos_of_mul_pos_right ((hw i hi).symm ▸ hv)
  have he : (∏ i ∈ range d, u (f i)) = volume d u := by
    exact prod_bij (fun i _ => f i) (fun _ hi => hb.mapsTo hi) (fun _ hi _ hj h => hb.injOn hi hj h)
      (fun _ hi => by obtain ⟨j,hj,h⟩ := hb.surjOn hi; exact ⟨j,hj,h⟩) (fun _ _ => rfl)
  have ht : (∏ i ∈ range d, w i * v i) = volume d v ^ (range d).card :=
    (prod_congr rfl hw).trans (prod_const _)
  have hp : volume d v ^ (range d).card ≤ ∏ i ∈ range d, w i * u (f i) := by
    rw [← ht,prod_mul_distrib,prod_mul_distrib,he]
    exact Nat.mul_le_mul_left _ (ha _ hn)
  rw [sum_congr rfl hw,sum_const,smul_eq_mul] at hs
  have hr := strict _ hv (fun i => w i * u (f i))
    (fun i hi => Nat.mul_pos (hwp i hi) (positive (hu u hn) (hb.mapsTo hi))) hp hs
  refine ⟨u,hn,f,hf,?_,?_⟩
  · intro i hi
    rw [full hv] at hi
    exact Nat.eq_of_mul_eq_mul_left (hwp i hi) ((hr i hi).trans (hw i hi).symm)
  intro x hx z hz e he heq
  apply (pair_test hf he).2 _ x hx z hz heq
  rw [pairs,pairs,full hv,full (hu u hn)]

end
end Frontier.Orbit
