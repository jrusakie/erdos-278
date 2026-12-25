import Frontier.Scale.Design

/-! Recover the hypotheses of the finite separation theorem. -/
namespace Frontier.Scale
open Finset
open scoped Classical
noncomputable section
variable {k t m r : ℕ} {D : Finset ℕ}
open Anchor Abundant Orbit
variable {p : Rows D m → ℕ}
namespace Design
variable (h : Design r k D m p)
include h
theorem privatePart : Private (moduli p) univ (period D) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    exact Nat.mul_pos (Nat.pos_of_dvd_of_pos (shared_dvd i) h.base.positive) (h.parts.prime i).pos
  · let i : Rows D m := Sum.inr ⟨0,h.positive⟩
    exact (show period D ∣ moduli p i from dvd_mul_right _ _).trans (dvd_lcm (mem_univ i))
  · intro i _
    rw [h.high]
    exact (h.parts.prime i).one_lt
  intro i _ j _ hn
  rw [h.high,h.high]
  exact (Nat.coprime_primes (h.parts.prime i) (h.parts.prime j)).mpr (h.parts.unique.ne hn)

theorem groups : Groups (moduli p) univ (longs D m) (period D) D := by
  refine ⟨⟨⟨fun q hq => (h.base.prime _ hq).pos,fun q hq t ht hn =>
    (Nat.coprime_primes (h.base.prime _ hq) (h.base.prime _ ht)).mpr hn⟩,
    rfl,subset_univ _,?_,?_⟩,fun q hq => (h.base.prime _ hq).one_lt,?_⟩
  · intro i hi
    rw [h.low,long_low hi]
  · intro i hi
    rw [h.low]
    apply short_low
    simpa only [mem_sdiff] using hi
  intro q hq
  unfold group
  simp only [h.low]
  refine Eq.trans (congrArg Finset.card ?_) (letters (⟨q,hq⟩ : ↥D) m)
  ext i
  simp only [mem_filter,mem_sdiff]

theorem large : Large (moduli p) univ (longs D m) (period D) D (2^(8*k)) := by
  refine ⟨Nat.two_pow_pos _,?_,?_⟩
  · intro i hi
    rw [h.high]
    apply h.parts.small i
    simpa only [mem_sdiff] using hi
  intro i hi
  rw [h.high,← pow_mul,← pow_mul,h.base.size,
    show 8*k*(width k*2) = 16*level k by unfold level; ring]
  exact h.parts.big i hi

theorem margin : ∀ i ∈ longs D m, (longs D m).card * (2^(8*k))^2 <
    rest (moduli p) (period D) i := by
  intro i hi
  rw [long_size,h.high]
  have h₁ : m ≤ 2^(4*k) := ((Nat.le_add_left _ _).trans_eq h.total).trans h.scale.capacity
  have h₂ : 2*k ≤ level k := by
    have hh := wide h.scale.start
    have := h.scale.start
    rw [level,mul_comm 2 k]
    exact Nat.mul_le_mul_left _ (by omega)
  refine lt_of_le_of_lt ?_ (h.parts.big i hi)
  refine (Nat.mul_le_mul_right _ h₁).trans ?_
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Design
end
end Frontier.Scale
