import Frontier.Range.Structure

/-! Separating the two kinds of rows is essential, since we aim
at the optimal leading constant in the logarithm of the count. -/
namespace Frontier.Range
open Finset Scale
open scoped Classical
noncomputable section
variable {k m r : ℕ} {D : Finset ℕ}
variable {p g : Rows D m → ℕ}

namespace Refit
variable (h : Refit r k D m p)
include h

theorem lower_length : level k*r ≤ bits (moduli p) := by
  let f (i) := Nat.log 2 (moduli p i) + 1
  have he : ∀ i ∈ longs D m, 2*level k ≤ f i := by
    intro i hi
    have hh : 2^(2*level k) ≤ moduli p i := by
      rw [moduli,long_low hi,two_mul,pow_add]
      exact Nat.mul_le_mul h.base.lower_period (h.base.lower_period.trans (h.big i hi).le)
    exact (Nat.le_log_of_pow_le (by decide : 1 < 2) hh).trans (Nat.le_succ _)
  have ht := sum_le_sum he
  rw [sum_const,long_size,smul_eq_mul,show m*(2*level k)=level k*(2*m) by ring] at ht
  exact ((Nat.mul_le_mul_left _ h.half).trans ht).trans (sum_le_sum_of_subset (subset_univ _))

theorem row_bits (i : Rows D m) :
    Nat.log 2 (moduli p i) + 1 ≤ (if i ∈ longs D m then 2*(ell D-2) else 0) + 17*k := by
  have hk := h.scale.start
  have ht := long_level hk
  have hl := (limits_ell hk h.base).1
  split
  · next hi =>
      have hd : Scale.period D ≤ 2^(ell D+1) :=
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
      have hh := Nat.mul_le_mul hd (h.price i hi)
      rw [← pow_add] at hh
      have hw := Nat.log_mono_right (b := 2) hh
      rw [Nat.log_pow (by decide)] at hw
      rw [moduli,long_low hi]
      omega
  next hi =>
    have hs : i ∈ univ \ longs D m := mem_sdiff.mpr ⟨mem_univ _,hi⟩
    have hh := Nat.mul_le_mul ((h.base.upper _ (short_low hs)).trans (Scale.width_le hk))
      (h.small i hs)
    rw [← pow_add] at hh
    have hw := Nat.log_mono_right (b := 2) hh
    rw [Nat.log_pow (by decide)] at hw
    rw [moduli]
    omega

theorem split_length : bits (moduli p) ≤ 2*((ell D-2)*m) + 17*k*r := by
  refine (sum_le_sum (s:=univ) (fun i _ => h.row_bits i)).trans_eq ?_
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,long_size,sum_const,card_univ,h.card,smul_eq_mul,smul_eq_mul]
  ring

theorem upper_length : bits (moduli p) ≤ 5*level k*r := by
  have hl := (limits_ell h.scale.start h.base).2
  have h₁ := long_level h.scale.start
  have hm : m ≤ r := (Nat.le_add_left _ _).trans_eq h.total
  calc
    _ ≤ _ := h.split_length
    _ ≤ 2*((ell D-2)*r) + 17*k*r :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm)) _
    _ = (2*(ell D-2)+17*k)*r := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end Refit
end
end Frontier.Range
