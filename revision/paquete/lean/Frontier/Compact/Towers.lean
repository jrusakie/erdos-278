import Frontier.Families

/-! No uniformly smaller list of sorted labels is possible on every
dyadic tower, even if labels are allowed to exceed their moduli. -/
namespace Frontier.Tower
open Finset Points

def row (i : ℕ) := 2^(i+1)

theorem pos (i : ℕ) : 0 < row i := Nat.two_pow_pos _
theorem next_row (k : ℕ) : row k = 2^k * 2 := pow_succ _ _
theorem next_set (k : ℕ) : range (k+1) = range k ∪ {k} := by
  rw [range_add_one,union_singleton]

theorem period (k : ℕ) : spanOf row (range k) = 2^k := by
  induction k with
  | zero => simp [spanOf]
  | succ k ih =>
    rw [next_set,span_union,span_one,ih,row,Nat.lcm_eq_right (pow_dvd_pow _ (Nat.le_succ k))]

theorem divides (k : ℕ) : spanOf row (range k) ∣ row k := by
  rw [period,next_row]
  exact Nat.dvd_mul_right _ _

theorem one (k : ℕ) : MinimumHoles row (range k) 1 := by
  induction k with
  | zero => simpa using empty_holes row
  | succ k ih =>
    have hh := ih.append pos k (by simp) (divides _)
    rw [period,next_row,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)] at hh
    rw [next_set]
    exact hh

variable {k z x : ℕ} {a : ℕ → ℕ}

theorem inherited (h : (clear row (range (k+1)) a).card = 1) :
    (clear row (range k) a).card = 1 := by
  have hh := append_count pos (divides k) a
  dsimp only at hh
  have hb : (fibre (expand (clear row (range k) a) (spanOf row (range k)) (row k))
      (row k) (a k)).card ≤ 1 :=
    (capacity (inside _ _ _) (dvd_refl _) (pos _) _).trans_eq (Nat.div_self (pos _))
  rw [← next_set,h] at hh
  have hq : row k / spanOf row (range k) = 2 := by
    rw [period,next_row,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  rw [hq] at hh
  omega

theorem two_lifts (hx : clear row (range k) a = {x}) :
    clear row (range (k+1)) a = remove {x,x+2^k} (row k) (a k) := by
  have hl := (mem_clear.mp (show x ∈ clear row (range k) a by rw [hx];simp)).1
  rw [period] at hl
  have he : expand {x} (2^k) (row k) = {x,x+2^k} := by
    symm
    apply eq_of_subset_of_card_le
    · have h₀ : x < row k := by rw [next_row];omega
      have h₁ : x+2^k < row k := by rw [next_row];omega
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · simp [expand,h₀,Nat.mod_eq_of_lt hl]
      · rw [mem_singleton] at hi
        rw [hi]
        simp [expand,h₁,Nat.mod_eq_of_lt hl]
    · rw [expand_card (singleton_subset_iff.mpr (mem_range.mpr hl))
        (by rw [next_row]; exact Nat.dvd_mul_right _ _),
        next_row,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),card_singleton,
        card_insert_of_notMem (by simp),card_singleton]
  rw [next_set,append_clear pos (divides k),period,hx,he]

theorem split (hz : clear row (range (k+1)) a = {z}) :
    ∃ x, clear row (range k) a = {x} ∧
      (z = x ∧ x+2^k ≤ a k ∨ z = x+2^k ∧ x ≤ a k) := by
  obtain ⟨x,hx⟩ := card_eq_one.mp (inherited (card_eq_one.mpr ⟨z,hz⟩))
  refine ⟨x,hx,?_⟩
  have hl := (mem_clear.mp (show x ∈ clear row (range k) a by rw [hx];simp)).1
  rw [period] at hl
  have h₀ : x < row k := by rw [next_row];omega
  have h₁ : x+2^k < row k := by rw [next_row];omega
  rw [two_lifts hx] at hz
  have ha (y : ℕ) (hy : y = x ∨ y = x+2^k) : y = z ↔ y ≠ a k % row k := by
    have hh := Finset.ext_iff.mp hz y
    have hm : y < row k := by omega
    simpa [remove,Nat.mod_eq_of_lt hm,hy] using hh.symm
  have := Nat.mod_le (a k) (row k)
  have h₂ := ha x (.inl rfl)
  have h₃ := ha (x+2^k) (.inr rfl)
  omega

end Frontier.Tower
