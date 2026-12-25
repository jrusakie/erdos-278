import Frontier.Compact.Sharp

/-! The first optimal labels in increasing row order attain the product
bound exactly. -/
namespace Frontier.Tower
open Finset Points

def greedy (i : ℕ) := 2^i - 1
variable {a : ℕ → ℕ} {k i : ℕ}

theorem first_hole (h : ∀ i < k, a i = greedy i) :
    clear row (range k) a = {greedy k} := by
  induction k with
  | zero => ext i; simp [mem_clear,spanOf,avoids,greedy]
  | succ k ih =>
    have hpos := Nat.two_pow_pos k
    have hh : greedy k + 2^k < row k := by rw [next_row,greedy]; omega
    have hl : greedy k < row k := by omega
    have he : greedy (k+1) = greedy k + 2^k := by unfold greedy; rw [pow_succ]; omega
    rw [two_lifts (ih (fun i hi => h i (by omega))),h k (Nat.lt_succ_self _),he]
    ext x
    simp only [remove,mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨(rfl|rfl),h⟩
      · exact (h rfl).elim
      · rfl
    · rintro rfl
      exact ⟨.inr rfl,by rw [Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hh]; omega⟩

theorem initial (h : (clear row (range k) a).card = 1) (hi : i ≤ k) :
    (clear row (range i) a).card = 1 := by
  induction k with
  | zero => rwa [Nat.eq_zero_of_le_zero hi]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hi with rfl|hi
    · exact h
    · exact ih (inherited h) (Nat.le_of_lt_succ hi)

theorem first (h : (clear row (range k) a).card = 1) (hi : i < k)
    (ha : ∀ j < i, a j = greedy j) : greedy i ≤ a i := by
  obtain ⟨z,hz⟩ := card_eq_one.mp (initial h hi)
  obtain ⟨x,hx,he⟩ := split hz
  rw [first_hole ha,singleton_inj] at hx
  rw [hx]
  exact he.elim (fun h => (Nat.le_add_right _ _).trans h.2) (fun h => h.2)

theorem full_budget (k : ℕ) :
    (clear row (range k) greedy).card = 1 ∧
    (∏ i ∈ range k, (greedy i+1)) = 2^(k.choose 2) := by
  refine ⟨card_eq_one.mpr ⟨_,first_hole fun _ _ => rfl⟩,?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ,ih,greedy,Nat.sub_add_cancel (Nat.two_pow_pos k),
      ← pow_add,Nat.choose_succ_succ,Nat.choose_one_right,Nat.add_comm k]

end Frontier.Tower
