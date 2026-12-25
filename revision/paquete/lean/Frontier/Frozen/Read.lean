import Frontier.Frozen.Colors
import Frontier.Orbit.Join

/-! Distinct prime cofactors suffice for frozen observations. -/
namespace Frontier.Frozen
open Finset Orbit
open scoped Classical
noncomputable section
variable {s : Finset ℕ} {a : Vector} {d k B : ℕ}

def form (d i : ℕ) := d * Family.size i

theorem form_pos (hd : 0 < d) (i : ℕ) : 0 < form d i := Nat.mul_pos hd (Family.positive i)

theorem form_eq (d : ℕ) {p : ℕ} (hp : p.Prime) : form d p = d*p := by
  rw [form,Family.size,max_eq_right hp.pos]

theorem low (d i : ℕ) : (form d i).gcd d = d := Nat.gcd_eq_right (Nat.dvd_mul_right _ _)

theorem high (hd : 0 < d) {p : ℕ} (hp : p.Prime) : rest (form d) d p = p := by
  rw [rest,low,form_eq _ hp,Nat.mul_div_cancel_left _ hd]

theorem simple (hd : 0 < d) (hs : Large s k) (hn : s.Nonempty) : Private (form d) s d := by
  refine ⟨form_pos hd,?_,?_,?_⟩
  · obtain ⟨i,hi⟩ := hn
    exact (Nat.dvd_mul_right d _).trans (show form d i ∣ spanOf (form d) s from dvd_lcm hi)
  · intro p hp
    rw [high hd (hs p hp).1]
    exact (hs p hp).1.one_lt
  intro i hi j hj he
  rw [high hd (hs i hi).1,high hd (hs j hj).1]
  exact (Nat.coprime_primes (hs i hi).1 (hs j hj).1).mpr he

theorem period (hd : 0 < d) (hs : Large s k) (hn : s.Nonempty) :
    spanOf (form d) s = d * base s := by
  have hh := simple hd hs hn
  have he : spanOf (rest (form d) d) s = base s := by
    refine (lcm_eq_prod (f := rest (form d) d) (s := s)
      (fun i hi j hj => hh.sep i hi j hj)).trans ?_
    exact prod_congr rfl fun i hi => high hd (hs i hi).1
  rw [← he,Cut.span_rest hh.pos hh.divides,Nat.mul_div_cancel' hh.divides]

theorem intrinsic (s : Finset ℕ) (d : ℕ) :
    spanOf id (s.image (form d)) = spanOf (form d) s := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact dvd_lcm hi
  exact lcm_dvd fun i hi => dvd_lcm (f := id) (mem_image_of_mem _ hi)

theorem read (hd : 0 < d) (hs : Large s k) (hn : s.Nonempty) (ha : ∀ i ∈ s, a i < d)
    (v : Vector) :
    observe id (s.image (form d)) (spanOf id (s.image (form d))) (fun x => v (x%d))
      (fun i => a (i/d)) = bill d (share s a) v := by
  have hr (i) (hi : i ∈ s) : a (form d i / d) = a i := by
    rw [form_eq _ (hs i hi).1,Nat.mul_div_cancel_left _ hd]
  rw [intrinsic,Packing.indexed (form d) a _ _ _ _ hr]
  refine Eq.trans ?_ (Eq.trans (scalar_dot hd (spanOf (form d) s) v (free (form d) s a)).symm ?_)
  · unfold observe
    apply sum_congr rfl
    intro x _
    by_cases h : avoids (form d) s a x <;> simp [free,h]
  apply sum_congr rfl
  intro x hx
  have h₀ := mem_range.mp hx
  change v (x%d) * profile (form d) s d a (x%d) = _
  rw [Nat.mod_eq_of_lt h₀,Nat.mul_comm,factors (simple hd hs hn) _ h₀]
  apply congrArg (· * v x)
  apply prod_congr rfl
  intro i hi
  rw [low,high hd (hs i hi).1]
  apply if_congr _ rfl rfl
  rw [Nat.ModEq,Nat.mod_eq_of_lt h₀,Nat.mod_eq_of_lt (ha i hi),eq_comm]

end
end Frontier.Frozen
