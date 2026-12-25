import Frontier.Distinct.Account

/-! The reference scores all the occupied congruence classes at
once. Losing even a single one cannot be offset by overlaps elsewhere. -/
namespace Frontier.Detection
open Finset
open scoped Classical
noncomputable section

variable {C : Type} [DecidableEq C] [Fintype C]
variable {p a : C → ℕ} {d e y : ℕ} {B : Panel C} {v u : Vector} {b : Ink}

def penalty (B : Panel C) (p : C → ℕ) (u : Vector) (b : Ink) (e y : ℕ) :=
  if seen B b e y then 0 else u y * size p

theorem allowance (hd : 0 < d) (hp : ∀ i, 1 < p i) (hB : B.Valid d) (a : C → ℕ)
    (u : Vector) (b : Ink) :
    B.score d p a u b + (∑ e ∈ levels d, ∑ y ∈ range d, penalty B p u b e y) ≤
      (levels d).card * (mass d u * size p) + (levels d).card * B.rows.card * total d p a u := by
  rw [split_score hd hB,← sum_add_distrib,Nat.mul_assoc (levels d).card B.rows.card,
      ← Nat.left_distrib,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro e _
  rw [mass,total,sum_mul,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro y _
  have hx := Nat.mul_le_mul_left (u y) (excess hp hB a b e y)
  rw [mul_add,mul_left_comm (u y) B.rows.card] at hx
  unfold penalty portion load
  by_cases h : seen B b e y
  · rw [ite_eq_left h,add_zero]
    rwa [ite_eq_left h] at hx
  · rw [ite_eq_right h]
    rw [ite_eq_right h,mul_zero,zero_add] at hx
    rw [add_comm]
    exact Nat.add_le_add_left hx _

theorem cover_all (hd : 0 < d) (hp : ∀ i, 1 < p i) (hB : B.Valid d)
    (ha : (levels d).card * B.rows.card * total d p a u < size p)
    (hs : (levels d).card * (mass d u * size p) ≤ B.score d p a u b) :
    labels d u ⊆ B.rows.image (move b) := by
  intro j hj
  obtain ⟨⟨e,y⟩,h,rfl⟩ := mem_image.mp hj
  obtain ⟨he,hy⟩ := mem_product.mp h
  by_contra ht
  have hn : ¬seen B b e y := ht
  have hz : size p ≤ penalty B p u b e y := by
    rw [penalty,ite_eq_right hn]
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (mem_filter.mp hy).2)
  have hh : size p ≤ ∑ e ∈ levels d, ∑ y ∈ range d, penalty B p u b e y :=
    hz.trans ((single_le_sum (f := penalty B p u b e) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Relabel.lt hy))).trans
        (single_le_sum (f := fun e => ∑ y ∈ range d, penalty B p u b e y) (fun _ _ => Nat.zero_le _) he))
  have hl := allowance hd hp hB a u b
  omega

theorem tight (hd : 0 < d) (hp : ∀ i, 1 < p i) (hB : B.Valid d)
    (hs : (levels d).card * (mass d u * size p) ≤ B.score d p a u b)
    (hi : Set.InjOn (move b) (↑B.rows)) (hc : labels d u ⊆ B.rows.image (move b))
    (he : e ∈ levels d) (hy : y ∈ live d u) :
    ∃ j ∈ B.rows, move b j = cell e y ∧ ∀ i, a i = y → i ∈ B.watch j := by
  have ht (r : ℕ) (hr : r ∈ levels d) (z : ℕ) (hz : z ∈ range d) :
      portion B p a u b r z ≤ u z * size p := by
    by_cases h : u z = 0
    · simp [portion,h]
    · have h' : seen B b r z := hc (mem_labels hr (mem_filter.mpr ⟨hz,h⟩))
      obtain ⟨j,_,_,hj⟩ := one_source hi h'
      rw [portion,hj,sum_singleton]
      exact Nat.mul_le_mul_left _ (restored_le _ _ _ _)
  have hr (r : ℕ) (hr : r ∈ levels d) :
      (∑ z ∈ range d, portion B p a u b r z) ≤ ∑ z ∈ range d, u z * size p :=
    sum_le_sum (ht r hr)
  have hb : ∑ r ∈ levels d, ∑ z ∈ range d, portion B p a u b r z =
      ∑ _r ∈ levels d, ∑ z ∈ range d, u z * size p := by
    apply le_antisymm (sum_le_sum hr)
    rw [← split_score hd hB,← sum_mul,sum_const,smul_eq_mul]
    exact hs
  have h₀ := (sum_eq_sum_iff_of_le (ht e he)).mp ((sum_eq_sum_iff_of_le hr).mp hb e he)
    y (mem_range.mpr (Relabel.lt hy))
  obtain ⟨j,hj,hj',hj''⟩ := one_source hi (show seen B b e y from hc (mem_labels he hy))
  rw [portion,hj'',sum_singleton] at h₀
  exact ⟨j,hj,hj',restored_imp hp (Nat.eq_of_mul_eq_mul_left
    (Nat.pos_of_ne_zero (mem_filter.mp hy).2) h₀)⟩

end
end Frontier.Detection
