import Frontier.Distinct.Panel
import Mathlib.Tactic.Linarith

/-! A one-row exchange. In an optimal assignment every marked cell is
close to the largest residual load. No random or generic tie breaking. -/
namespace Frontier.Detection
open Finset
open scoped Classical
noncomputable section
variable {C : Type} [DecidableEq C] [Fintype C]
variable {p a : C → ℕ} {v u : Vector} {y d D : ℕ}

def rest (p a : C → ℕ) (v : Vector) (i : C) (y : ℕ) :=
  v y * ∏ j ∈ univ.erase i, letter p a y j

omit [DecidableEq C] in
theorem weight_pos (hp : ∀ i, 1 < p i) (a : C → ℕ) (y : ℕ) : 0 < weight p a y :=
  Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr (fun i _ => (letter_pos hp a y i).ne'))

theorem split_load (p a : C → ℕ) (v : Vector) (i : C) (y : ℕ) :
    load p a v y = rest p a v i y * letter p a y i := by
  rw [load,weight,rest,← prod_erase_mul _ _ (mem_univ i),Nat.mul_assoc]

theorem remove_one (hp : ∀ i, 1 < p i) (ha : Range d a) (v : Vector) (i : C) :
    total d p a v + rest p a v i (a i) = ∑ y ∈ range d, rest p a v i y * p i := by
  have he : rest p a v i (a i) =
      ∑ y ∈ range d, if a i = y then rest p a v i y else 0 := by
    rw [sum_ite_eq,ite_eq_left (mem_range.mpr (ha i))]
  rw [total,he,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rw [split_load _ _ _ i, letter]
  split
  · rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (hp i).le]
  · exact Nat.add_zero _

theorem exchange (hp : ∀ i, 1 < p i) (ho : Optimal d p a v) (i : C) (hy : y < d) :
    rest p a v i y ≤ rest p a v i (a i) := by
  let b := Function.update a i y
  have hb : Range d b := by
    intro j
    by_cases h : j = i
    · simpa only [b,h,Function.update_self] using hy
    · simpa only [b,Function.update_of_ne h] using (ho.1 j)
  have he : rest p b v i = rest p a v i := by
    funext y
    unfold rest
    congr 1
    apply prod_congr rfl
    intro j hj
    rw [letter,letter,show b j = a j from Function.update_of_ne (mem_erase.mp hj).1 _ _]
  have h₁ := remove_one hp ho.1 v i
  have h₂ := remove_one hp hb v i
  rw [he,show b i = y from Function.update_self _ _ _] at h₂
  have h₃ := ho.2 b hb
  omega

theorem exchange_load (hp : ∀ i, 1 < p i) (ho : Optimal d p a v)
    (hi : ∀ i, D < p i) (i : C) (hy : y < d) :
    D * load p a v y ≤ (D+1) * load p a v (a i) := by
  have hh : D * p i ≤ (D+1) * (p i-1) := by
    rw [Nat.add_mul,one_mul]
    have he : D * p i = D * (p i-1) + D := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one,Nat.sub_add_cancel (hp i).le]
    exact he.le.trans (Nat.add_le_add_left (by have := hi i; omega) _)
  rw [split_load p a v i,split_load p a v i (a i),
    show letter p a (a i) i = p i-1 from ite_eq_left rfl,
    mul_left_comm D,mul_left_comm (D+1)]
  exact Nat.mul_le_mul (exchange hp ho i hy) ((Nat.mul_le_mul_left D (letter_le _ _ _ _)).trans hh)

omit [DecidableEq C] in
theorem one_load (hy : y < d) (p a : C → ℕ) (v : Vector) : load p a v y ≤ total d p a v :=
  single_le_sum (f := load p a v) (fun _ _ => Nat.zero_le _) (mem_range.mpr hy)

omit [DecidableEq C] in
theorem supplied (ha : total d p a v < size p) (hy : y ∈ live d v) :
    ∃ i, a i = y := by
  by_contra! h
  have he : weight p a y = size p := prod_congr rfl fun i _ => ite_eq_right (h i)
  have hh := (one_load (Relabel.lt hy) p a v).trans_lt ha
  rw [load,he] at hh
  exact (not_le_of_gt hh) (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (mem_filter.mp hy).2))

theorem balanced (hp : ∀ i, 1 < p i) (ho : Optimal d p a v) (hi : ∀ i, D < p i)
    (ha : total d p a v < size p) {z : ℕ} (hz : z ∈ live d v) (hy : y < d) :
    D * load p a v y ≤ (D+1) * load p a v z := by
  obtain ⟨i,rfl⟩ := supplied ha hz
  exact exchange_load hp ho hi i hy

theorem hits_live (hp : ∀ i, 1 < p i) (ho : Optimal d p a v)
    (hv : (live d v).Nonempty) (i : C) : a i ∈ live d v := by
  obtain ⟨z,hz⟩ := hv
  have hh := exchange_load hp ho hp i (Relabel.lt hz)
  refine mem_filter.mpr ⟨mem_range.mpr (ho.1 i),?_⟩
  intro he
  rw [one_mul,load,load,he,zero_mul,mul_zero] at hh
  exact (Nat.not_le_of_lt (Nat.mul_pos (Nat.pos_of_ne_zero (mem_filter.mp hz).2)
    (weight_pos hp a z))) hh

end
end Frontier.Detection
