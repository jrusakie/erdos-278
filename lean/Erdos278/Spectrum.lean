import Erdos278.Volume

/-!
# An arithmetic formula for the entire distribution

The expression `spectrum S d q` uses only coordinate sizes, the incidence
matrix, and rational arithmetic. The sum is over families of subsets of the
list of supports. No assignment of letters occurs in the expression.
-/

noncomputable section
open scoped Classical
open Finset
namespace Erdos278

theorem pow_sum_int {K : Type*} (s : Finset K) (f : K → ℤ)
    {q : ℚ} (hq : q ≠ 0) :
    q ^ (∑ i ∈ s, f i) = ∏ i ∈ s, q ^ f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, zpow_add₀ hq, ih]

variable {I J : Type*} {D : J → Type*} [Fintype I] [Fintype J]
local notation "Ω" => Word D

def term (S : I → Finset J) (d : J → ℕ) (q : ℚ) (T : Finset I) : ℚ :=
  q ^ contribution S d T - 1

def spectrum (S : I → Finset J) (d : J → ℕ) (q : ℚ) : ℚ :=
  ∑ F ∈ (nonemptyParts I).powerset,
    (choices S d F : ℚ) * ∏ T ∈ F, term S d q T

variable [∀ j, Fintype (D j)]
local notation "d₀" => (fun j => Fintype.card (D j))

theorem pointwise_expansion (S : I → Finset J) (a : I → Ω) {q : ℚ} (hq : q ≠ 0) :
    q ^ (covered S a).ncard =
      ∑ F ∈ (nonemptyParts I).powerset,
        if allowed S F a then ∏ T ∈ F, term S d₀ q T else 0 := by
  let f : Finset I → ℚ := fun T => if meets S a T then term S d₀ q T else 0
  calc
    q ^ (covered S a).ncard = ∏ T ∈ nonemptyParts I, (1 + f T) := by
      rw [← zpow_natCast, covered_card S a, pow_sum_int _ _ hq]
      apply prod_congr rfl
      intro T _
      by_cases h : meets S a T
      · simp [f, h, term]
      · simp [f, h]
    _ = _ := by
      rw [prod_one_add]
      apply sum_congr rfl
      intro F _
      unfold f allowed
      rw [prod_ite_zero]
      congr 1

theorem spectrum_eq_sum [∀ j, Nonempty (D j)] (S : I → Finset J)
    {q : ℚ} (hq : q ≠ 0) :
    spectrum S d₀ q = ∑ a : I → Ω, q ^ (covered S a).ncard := by
  simp_rw [pointwise_expansion S _ hq]
  rw [sum_comm]
  unfold spectrum
  apply sum_congr rfl
  intro F _
  rw [← count_allowed (D := D) S F, Fintype.card_subtype, ← sum_filter]
  simp only [sum_const, nsmul_eq_mul]

end Erdos278
