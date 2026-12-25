import Frontier.Distinct.Balance
import Frontier.Linear

namespace Frontier.Detection
open Finset
open scoped Classical
noncomputable section
variable {C : Type} [DecidableEq C] [Fintype C]
variable {p a b : C → ℕ} {v u : Vector} {y d D : ℕ} {f : ℕ → ℕ}

theorem mass_live (d : ℕ) (u : Vector) : mass d u = ∑ z ∈ live d u, u z := by
  rw [mass,live,sum_filter]
  apply sum_congr rfl
  intro z _
  by_cases h : u z = 0 <;> simp [h]

theorem not_empty (h : 0 < mass d v) : (live d v).Nonempty := by
  by_contra ht
  rw [mass_live,not_nonempty_iff_eq_empty.mp ht,sum_empty] at h
  exact Nat.lt_irrefl _ h

theorem limitMass (T n m : ℕ) (hn : n ≤ T) (h : (4*T+1)^2 * m ≤ (4*T+1+1)^2 * n) :
    m ≤ n := by
  by_contra! h'
  have he := (Nat.mul_le_mul_left ((4*T+1)^2) (show n+1 ≤ m from h')).trans h
  nlinarith [Nat.mul_le_mul_right T hn]

omit [DecidableEq C] in
theorem same_weight (p : C → ℕ) (ha : ∀ i, a i ∈ live d v)
    (hf : Carries d v u f) (he : ∀ i, b i = f (a i)) {z : ℕ} (hz : z ∈ live d v) :
    weight p b (f z) = weight p a z := by
  apply prod_congr rfl
  intro i _
  exact if_congr ⟨fun h => hf.1.2.1 (ha i) hz ((he i).symm.trans h),
    fun h => (he i).trans (congrArg f h)⟩ rfl rfl

theorem across (D x y z w : ℕ)
    (hu : D*x ≤ (D+1)*y) (hv : D*z ≤ (D+1)*w) (hm : y ≤ z) :
    D^2 * x ≤ (D+1)^2 * w := by
  calc
    _ = D*(D*x) := by ring
    _ ≤ D*((D+1)*y) := Nat.mul_le_mul_left _ hu
    _ ≤ D*((D+1)*z) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm)
    _ = (D+1)*(D*z) := by ring
    _ ≤ (D+1)*((D+1)*w) := Nat.mul_le_mul_left _ hv
    _ = _ := by ring

theorem recover_mass (hp : ∀ i, 1 < p i) (hi : ∀ i, 4*mass d v+1 < p i)
    (ha : Optimal d p a v) (hb : Optimal d p b u) (hv : total d p a v < size p)
    (hu : total d p b u < size p) (hm : mass d v = mass d u)
    (hf : Carries d v u f) (he : ∀ i, b i = f (a i)) :
    ∀ z ∈ live d v, u (f z) = v z := by
  have hh : ∑ z ∈ live d v, u (f z) = ∑ z ∈ live d v, v z := by
    rw [← Relabel.reindex (g := u) hf,← mass_live,← mass_live,hm]
  suffices h : ∀ z ∈ live d v, u (f z) ≤ v z from (sum_eq_sum_iff_of_le h).mp hh
  intro z hz
  have hv' : (live d v).Nonempty := ⟨z,hz⟩
  have hw : ∃ w ∈ live d v, u (f w) ≤ v w := by
    by_contra! h
    exact (ne_of_lt (sum_lt_sum_of_nonempty hv' h)) hh.symm
  obtain ⟨w,hw,huw⟩ := hw
  have hs {x : ℕ} (hx : x ∈ live d v) := same_weight p (hits_live hp ha hv') hf he hx
  have hl : load p b u (f w) ≤ load p a v w := by
    rw [load,load,hs hw]
    exact Nat.mul_le_mul_right _ huw
  have hr := across _ _ _ _ _
    (balanced hp hb hi hu (hf.1.1 hw) (Relabel.lt (hf.1.1 hz)))
    (balanced hp ha hi hv hz (Relabel.lt hw)) hl
  have ht : v z ≤ mass d v :=
    single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Relabel.lt hz))
  rw [load,load,hs hz,← Nat.mul_assoc,← Nat.mul_assoc] at hr
  exact limitMass _ _ _ ht (Nat.le_of_mul_le_mul_right hr (weight_pos hp a z))

end
end Frontier.Detection
