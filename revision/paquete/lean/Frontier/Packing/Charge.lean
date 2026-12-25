import Frontier.Packing.Slice

/-! No assumption that the competing labels of the copies agree. -/
namespace Frontier.Packing
open Finset
open scoped Classical
noncomputable section
variable {D q m : ℕ} {a c F : Vector} {s : Finset ℕ}

theorem point (m : ℕ) (s : Finset ℕ) (F a c : Vector) (x z : ℕ) :
    F x ≤ (if missed m s a c x z then F x else 0) +
      ∑ t ∈ s, if z ≡ c t [MOD t] then if x ≡ a t [MOD m] then F x else 0 else 0 := by
  by_cases h : missed m s a c x z
  · rw [ite_eq_left h]
    exact Nat.le_add_right _ _
  rw [ite_eq_right h,zero_add]
  unfold missed at h
  push Not at h
  obtain ⟨t,ht,hx,hz⟩ := h
  exact le_trans (le_of_eq (by rw [ite_eq_left hz,ite_eq_left hx]))
    (single_le_sum (f := fun t => if z ≡ c t [MOD t] then
      if x ≡ a t [MOD m] then F x else 0 else 0) (fun _ _ => Nat.zero_le _) ht)

theorem slice (q m : ℕ) (s : Finset ℕ) (F a c : Vector) (z : ℕ) :
    total q F ≤ (∑ x ∈ range q, if missed m s a c x z then F x else 0) +
      ∑ t ∈ s, if z ≡ c t [MOD t] then saved q m F (a t) else 0 := by
  have hh := sum_le_sum (s := range q) (fun x _ => point m s F a c x z)
  rw [sum_add_distrib,sum_comm (s := range q) (t := s)] at hh
  apply hh.trans
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro t _
  by_cases h : z ≡ c t [MOD t] <;> simp [h,saved]

theorem times {t : ℕ} (hD : 0 < D) (ht : t ∣ D) (c V : ℕ) :
    (∑ z ∈ range D, if z ≡ c [MOD t] then V else 0) = D/t * V := by
  rw [← constant_project ht (Nat.mod_lt c (Nat.pos_of_dvd_of_pos ht hD))]
  unfold project
  rw [sum_mul]
  apply sum_congr rfl
  intro z _
  by_cases hh : z%t = c%t <;> simp [Nat.ModEq,hh]

theorem charge (hD : 0 < D) (hs : ∀ t ∈ s, t ∣ D) (hw : ∑ t ∈ s, D/t ≤ D)
    (q : ℕ) (hm : 0 < m) (F a c : Vector) :
    ∃ r, D * left q m F r ≤ cost q D m s F a c := by
  obtain ⟨r,hr⟩ := largest q hm F
  refine ⟨r,?_⟩
  have hh := sum_le_sum (s := range D) (fun z _ => slice q m s F a c z)
  rw [sum_const,card_range,smul_eq_mul,sum_add_distrib,
    sum_comm (s := range D) (t := s)] at hh
  have hi : D * total q F ≤ cost q D m s F a c + D * saved q m F r := by
    refine hh.trans (Nat.add_le_add_left ?_ _)
    apply le_trans _ (Nat.mul_le_mul_right _ hw)
    rw [sum_mul]
    apply sum_le_sum
    intro t ht
    rw [times hD (hs _ ht)]
    exact Nat.mul_le_mul_left _ (hr _)
  rw [← balance q m F r,Nat.mul_add] at hi
  exact Nat.le_of_add_le_add_right hi

end
end Frontier.Packing
