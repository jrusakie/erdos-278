import Frontier.Scale.Design

/-! Binary length of all moduli. All logarithms are integer floors. -/
namespace Frontier.Scale
open Finset
open scoped Classical
noncomputable section
variable {k t m r : ℕ} {D : Finset ℕ}
open Anchor Abundant Orbit
variable {p : Rows D m → ℕ}
def bits {I : Type*} [Fintype I] (n : I → ℕ) := ∑ i, (Nat.log 2 (n i) + 1)

namespace Design
variable (h : Design r k D m p)
include h

theorem level_large : 8 ≤ level k := h.scale.start.trans (k_le k)

theorem low_bits : 16 * level k * m ≤ bits (moduli p) := by
  let f (i) := Nat.log 2 (moduli p i) + 1
  have he : ∀ i ∈ longs D m, 16 * level k ≤ f i := by
    intro i hi
    have hh := Nat.le_mul_of_pos_left (p i) (Nat.pos_of_dvd_of_pos (shared_dvd i) h.base.positive)
    have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) ((h.parts.big i hi).le.trans hh)
    exact hl.trans (Nat.le_succ _)
  have ht := sum_le_sum he
  rw [sum_const,long_size,smul_eq_mul,mul_comm m] at ht
  exact ht.trans (sum_le_sum_of_subset (subset_univ _))

theorem lower_length : 8 * level k * r ≤ bits (moduli p) := by
  have hh := Nat.mul_le_mul_left (8*level k) h.half
  rw [show 8*level k*(2*m)=16*level k*m by ring] at hh
  exact hh.trans h.low_bits

theorem upper_length : bits (moduli p) ≤ 35 * level k * r := by
  have he (i : Rows D m) (_ : i ∈ univ) : Nat.log 2 (moduli p i) + 1 ≤ 35 * level k := by
    have hw := (Nat.le_of_dvd h.base.positive (shared_dvd i)).trans
      (h.base.upper_period h.scale.start)
    have hm : moduli p i ≤ 2^(34*level k) := by
      have hh := Nat.mul_le_mul hw (h.parts.upper i)
      rwa [← pow_add,show 2*level k+32*level k=34*level k by omega] at hh
    have hl := Nat.log_mono_right (b := 2) hm
    rw [Nat.log_pow (by decide)] at hl
    have := h.level_large
    omega
  have hv := sum_le_sum he
  rwa [sum_const,card_univ,h.card,smul_eq_mul,mul_comm r] at hv

end Design

end
end Frontier.Scale
