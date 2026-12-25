import Frontier.Range.Refit

/-! The structural part of Scale.Design and Scale.Private with the
weaker lower bound for long private primes. In particular we do
not assume the pointwise decoding hypothesis Abundant.Large. -/
namespace Frontier.Range
open Finset Scale
open scoped Classical
noncomputable section
variable {k m r : ℕ} {D : Finset ℕ}
variable {p g : Rows D m → ℕ}
open Anchor Abundant Orbit

namespace Refit
variable (h : Refit r k D m p)
include h

theorem card : Fintype.card (Rows D m) = r := (size _ _).trans h.total

theorem half : r ≤ 2 * m := by
  have := h.scale.lower
  have := h.base.cost
  have := h.total
  omega

theorem positive : 0 < m := by
  have := h.half
  have := h.scale.lower
  have := h.scale.start
  have := index_le k
  omega

theorem common (i : Rows D m) : (p i).Coprime (Scale.period D) :=
  h.base.coprime h.scale.start (h.prime i) (h.lower i)

theorem low (i : Rows D m) : Anchor.low (moduli p) (Scale.period D) i = shared D m i := by
  rw [Anchor.low,moduli,(h.common i).gcd_mul_right_cancel,Nat.gcd_eq_left (shared_dvd i)]

theorem high (i : Rows D m) : rest (moduli p) (Scale.period D) i = p i := by
  have he := h.low i
  unfold Anchor.low at he
  rw [rest,he,moduli,Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos (shared_dvd i) h.base.positive)]

theorem inj : Function.Injective (moduli p) := by
  intro i j he
  apply h.unique
  rw [← h.high i,← h.high j,rest,rest,he]

theorem free (i : Rows D m) : Squarefree (moduli p i) := by
  have hc := (h.common i).symm.of_dvd_left (shared_dvd i)
  exact (Nat.squarefree_mul hc).mpr ⟨(Scale.squarefree h.base.prime).squarefree_of_dvd
    (shared_dvd i),(h.prime i).squarefree⟩

theorem privatePart : Private (moduli p) univ (Scale.period D) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    exact Nat.mul_pos (Nat.pos_of_dvd_of_pos (shared_dvd i) h.base.positive) (h.prime i).pos
  · let i : Rows D m := Sum.inr ⟨0,h.positive⟩
    exact (show Scale.period D ∣ moduli p i from dvd_mul_right _ _).trans (dvd_lcm (mem_univ i))
  · intro i _
    rw [h.high]
    exact (h.prime i).one_lt
  intro i _ j _ hn
  rw [h.high,h.high]
  exact (Nat.coprime_primes (h.prime i) (h.prime j)).mpr (h.unique.ne hn)

theorem groups : Groups (moduli p) univ (longs D m) (Scale.period D) D := by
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

theorem short_bound : ∀ i ∈ univ \ longs D m, rest (moduli p) (Scale.period D) i ≤ 2^(8*k) := by
  intro i hi
  rw [h.high]
  exact h.small _ hi

theorem margin : ∀ i ∈ longs D m, (longs D m).card * (2^(8*k))^2 <
    rest (moduli p) (Scale.period D) i := by
  intro i hi
  rw [long_size,h.high]
  have h₁ : m ≤ 2^(4*k) := ((Nat.le_add_left _ _).trans_eq h.total).trans h.scale.capacity
  have hh := long_level h.scale.start
  refine lt_of_le_of_lt (le_trans ?_ h.base.lower_period) (h.big i hi)
  refine (Nat.mul_le_mul_right _ h₁).trans ?_
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem recognized : Recognized (moduli p) univ := by
  have hh : 1 < (longs D m).card := by
    rw [long_size]
    have := h.scale.start
    have := index_le k
    have := h.half
    have := h.scale.lower
    omega
  have hw : 1 < D.card := by
    rw [h.base.size]
    have := wide h.scale.start
    have := h.scale.start
    omega
  exact recognize h.privatePart h.groups hh hw
    (fun i hi => h.short_bound i (by simpa only [mem_sdiff] using hi)) h.margin

end Refit
end
end Frontier.Range
