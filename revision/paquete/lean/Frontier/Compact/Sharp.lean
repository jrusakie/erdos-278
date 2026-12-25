import Frontier.Compact.Towers

/-! Exact optimal size of nonnegative labels in a dyadic tower. -/
namespace Frontier.Tower
open Finset Points

variable {a : ℕ → ℕ} {k z : ℕ}

theorem paid (hz : clear row (range k) a = {z}) {w : ℕ → ℕ} (hw : Monotone w) :
    w 0 * (∏ i ∈ range k, w (2^i)) ≤ w z * (∏ i ∈ range k, w (a i)) := by
  induction k generalizing z with
  | zero => simpa using hw (Nat.zero_le z)
  | succ k ih =>
    obtain ⟨x,hx,h⟩ := split hz
    have hh : w x * w (2^k) ≤ w z * w (a k) := by
      rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
      · exact Nat.mul_le_mul_left _ (hw (by omega))
      · rw [Nat.mul_comm (w x)]
        exact Nat.mul_le_mul (hw (by omega)) (hw h)
    rw [prod_range_succ,prod_range_succ,← Nat.mul_assoc]
    apply (Nat.mul_le_mul_right _ (ih hx)).trans
    rw [Nat.mul_right_comm,Nat.mul_comm (∏ i ∈ range k, w (a i)),← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hh

theorem lower (h : (clear row (range (k+1)) a).card = 1) {w : ℕ → ℕ} (hw : Monotone w) :
    w 0 * (∏ i ∈ range k, w (2^i)) ≤ ∏ i ∈ range (k+1), w (a i) := by
  obtain ⟨z,hz⟩ := card_eq_one.mp h
  obtain ⟨x,hx,he⟩ := split hz
  have hm : x ≤ a k := he.elim (fun h => (Nat.le_add_right _ _).trans h.2) (fun h => h.2)
  rw [prod_range_succ,Nat.mul_comm _ (w (a k))]
  exact (paid hx hw).trans (Nat.mul_le_mul_right _ (hw hm))

theorem minimum_product (h : (clear row (range (k+1)) a).card = 1) :
    (∏ i ∈ range k, (2^i + 1)) ≤ ∏ i ∈ range (k+1), (a i + 1) := by
  simpa using lower h (w := (· + 1)) (fun _ _ h => Nat.add_le_add_right h _)

theorem leaves_zero (h : ∀ i < k, a i = 2^i) : clear row (range k) a = {0} := by
  induction k with
  | zero => ext i; simp [mem_clear,spanOf,avoids]
  | succ k ih =>
    have hh : 2^k < row k := by rw [next_row]; have := Nat.two_pow_pos k; omega
    rw [two_lifts (ih (fun i hi => h i (by omega))),h k (Nat.lt_succ_self _),Nat.zero_add]
    have hn := (Nat.two_pow_pos k).ne'
    ext x
    rw [remove,mem_filter,mem_insert,mem_singleton,mem_singleton]
    constructor
    · rintro ⟨(rfl|rfl),h⟩
      · rfl
      · exact (h rfl).elim
    · rintro rfl
      exact ⟨.inl rfl,by rw [Nat.zero_mod,Nat.mod_eq_of_lt hh]; exact hn.symm⟩

def labels (k i : ℕ) := if i < k then 2^i else 0

theorem attain (k : ℕ) (w : ℕ → ℕ) :
    clear row (range (k+1)) (labels k) = {2^k} ∧
    (∏ i ∈ range (k+1), w (labels k i)) = w 0 * ∏ i ∈ range k, w (2^i) := by
  have ha (i : ℕ) (hi : i < k) : labels k i = 2^i := ite_eq_left hi
  constructor
  · have hh : 2^k < row k := by rw [next_row]; have := Nat.two_pow_pos k; omega
    rw [two_lifts (leaves_zero ha),show labels k k = 0 by simp [labels],Nat.zero_add]
    have hn := (Nat.two_pow_pos k).ne'
    ext x
    rw [remove,mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨(rfl|rfl),h⟩
      · exact (h rfl).elim
      · rfl
    · rintro rfl
      exact ⟨.inr rfl,by rw [Nat.zero_mod,Nat.mod_eq_of_lt hh]; exact hn⟩
  · rw [prod_range_succ,Nat.mul_comm,show labels k k = 0 by simp [labels]]
    exact congrArg (w 0 * ·) (prod_congr rfl fun i hi => congrArg w (ha _ (mem_range.mp hi)))

end Frontier.Tower
