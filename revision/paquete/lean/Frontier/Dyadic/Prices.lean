import Frontier.Dyadic.Weights

/-! Two residues have only two orientations. Every list of legal
tests is priced by two nonnegative integer weights. -/
namespace Frontier
open Finset
open scoped Classical
noncomputable section

namespace Dyadic
variable {U : Set Vector} {v : Vector} {m y : ℕ} {T : ℕ → Test}

def swap : Ink := fun j => j.2 + 1

theorem swap_miss {A : Test} (hA : Legal 2 A) (hy : y < 2) :
    Miss A swap y ↔ Miss A Prod.snd (1-y) := by
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  apply not_congr
  obtain ⟨hd,_⟩ := hA j hj
  unfold Nat.ModEq swap
  rcases Nat.prime_two.eq_one_or_self_of_dvd _ hd with he|he <;> rw [he] <;> omega

def pay (m : ℕ) (T : ℕ → Test) (y : ℕ) :=
  ∑ z ∈ range m, if Miss (T z) Prod.snd y then 1 else 0

theorem standard (m : ℕ) (T : ℕ → Test) (v : Vector) :
    invoice 2 v Prod.snd m T = pay m T 0 * v 0 + pay m T 1 * v 1 := by
  unfold invoice pay
  rw [sum_mul,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  simp [response,sum_range_succ,ite_mul]

theorem swapped (ht : ∀ z < m, Legal 2 (T z)) (v : Vector) :
    invoice 2 v swap m T = pay m T 0 * v 1 + pay m T 1 * v 0 := by
  unfold invoice pay
  rw [sum_mul,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro z hz
  have hh := ht z (mem_range.mp hz)
  have he := swap_miss hh (by decide : 0 < 2)
  have hf := swap_miss hh (by decide : 1 < 2)
  simp [response,sum_range_succ,ite_mul,he,hf,add_comm]

def sortedBill (a b : ℕ) (v : Vector) := max a b * low v + min a b * high v

theorem cheapest (a b : ℕ) (v : Vector) :
    sortedBill a b v = min (a*v 0 + b*v 1) (a*v 1 + b*v 0) := by
  unfold sortedBill low high
  rcases le_total a b with hab|hab <;> rcases le_total (v 0) (v 1) with hu|hu
  case' inl.inl => rw [max_eq_right hab,min_eq_left hab,min_eq_left hu,max_eq_right hu,
      Nat.add_comm (b * v 0),min_eq_right]
  case' inl.inr => rw [max_eq_right hab,min_eq_left hab,min_eq_right hu,max_eq_left hu,
      Nat.add_comm (b * v 1),min_eq_left]
  case' inr.inl => rw [max_eq_left hab,min_eq_right hab,min_eq_left hu,max_eq_right hu,min_eq_left]
  case' inr.inr => rw [max_eq_left hab,min_eq_right hab,min_eq_right hu,max_eq_left hu,min_eq_right]
  all_goals
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hab
    simp only [Nat.add_mul]
    have := Nat.mul_le_mul_left c hu
    omega

theorem to_prices (h : Weights U v) : PriceLe 2 U v := by
  intro m T ht
  let a := pay m T 0
  let b := pay m T 1
  obtain ⟨u,hu,hw⟩ := h (max a b) (min a b) (min_le_max)
  change sortedBill a b u ≤ sortedBill a b v at hw
  rw [cheapest,cheapest] at hw
  rw [standard]
  rcases le_total (a*u 0+b*u 1) (a*u 1+b*u 0) with h|h
  · refine ⟨u,hu,Prod.snd,?_⟩
    rw [standard]
    rw [min_eq_left h] at hw
    exact hw.trans (min_le_left _ _)
  · refine ⟨u,hu,swap,?_⟩
    rw [swapped ht]
    rw [min_eq_right h] at hw
    exact hw.trans (min_le_left _ _)

end Dyadic

theorem two_prices_iff {U : Set Vector} {v : Vector} :
    PriceLe 2 U v ↔ Dyadic.Weights U v :=
  ⟨fun h => Dyadic.weights (by decide : Nat.Coprime 1 2) h.tail.distinct, Dyadic.to_prices⟩

theorem distinct_two_iff {K : ℕ} (hK : K.Coprime 2) {U : Set Vector} {v : Vector} :
    DistinctTailLe (2*K) 2 U v ↔ PriceLe 2 U v :=
  ⟨fun h => Dyadic.to_prices (Dyadic.weights hK h),fun h => h.tail.distinct⟩

end
end Frontier
