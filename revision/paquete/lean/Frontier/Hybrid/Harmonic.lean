import Frontier.Hybrid.Limited

/-! A finite dyadic estimate. Sum of a box size over earlier choices
with the remaining budget divided by their product. -/
namespace Frontier.Hybrid
open Finset
variable {I J : Type*}

theorem harmonic (m k : ℕ) :
    ∑ i ∈ range (2^k), m / (i+1) ≤ m * (k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.mul_two,sum_range_add,Nat.mul_succ m (k+1)]
    apply Nat.add_le_add ih
    calc
      _ ≤ ∑ _ ∈ range (2^k), m / 2^k := by
        apply sum_le_sum
        intro i _
        exact Nat.div_le_div_left (by omega) (Nat.two_pow_pos k)
      _ = 2^k * (m / 2^k) := by rw [sum_const,card_range,smul_eq_mul]
      _ ≤ m := Nat.mul_div_le _ _

theorem harmonic_le (m : ℕ) {n k : ℕ} (h : n ≤ 2^k) :
    ∑ i ∈ range n, m / (i+1) ≤ m * (k+1) :=
  (sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => Nat.zero_le _)).trans (harmonic m k)

theorem sum_flat (l : List I) (f : I → List J) (g : J → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun i => ((f i).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,
      List.map_cons,List.sum_cons]

theorem sum_list_range (n : ℕ) (g : ℕ → ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,ih,sum_range_succ]

theorem list_compare {l : List I} {f g : I → ℕ} (h : ∀ i ∈ l, f i ≤ g i) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact Nat.add_le_add (h i List.mem_cons_self) (ih (fun _ h' => h _ (List.mem_cons_of_mem _ h')))

theorem list_mul (l : List I) (f : I → ℕ) (m : ℕ) :
    (l.map fun i => f i * m).sum = (l.map f).sum * m := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons,ih,add_mul]

theorem list_ones (l : List I) : (l.map fun _ => 1).sum = l.length := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons,ih,List.length_cons,add_comm]

end Frontier.Hybrid
