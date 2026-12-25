import Frontier.Range.Prime

/-! Replace just the long private primes. No change of the shared
coordinates or the short private primes is permitted. -/
namespace Frontier.Range
open Finset Scale
open scoped Classical
noncomputable section
variable {k m r : ℕ} {D : Finset ℕ}
variable {p g : Rows D m → ℕ}

structure Refit (r k : ℕ) (D : Finset ℕ) (m : ℕ) (p : Rows D m → ℕ) : Prop where
  scale : Bracket r k
  base : Pool k D
  total : short D + m = r
  prime : ∀ i, Nat.Prime (p i)
  unique : Function.Injective p
  lower : ∀ i, 2^(4*k) < p i
  small : ∀ i ∈ univ \ longs D m, p i ≤ 2^(8*k)
  big : ∀ i ∈ longs D m, Scale.period D < p i
  price : ∀ i ∈ longs D m, p i ≤ 2^(ell D + 16*k)

def splice (p g : Rows D m → ℕ) (i : Rows D m) :=
  if i ∈ longs D m then g i else p i

theorem refit (h : Design r k D m p) (hg : Fresh k D g) :
    Refit r k D m (splice p g) := by
  have hh := long_level h.scale.start
  have hl : 2^(4*k) ≤ Scale.period D :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4*k ≤ level k)).trans h.base.lower_period
  have ht : 2^(8*k) ≤ Scale.period D :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8*k ≤ level k)).trans h.base.lower_period
  have hs (i) (hi : i ∉ longs D m) (j) : p i < g j :=
    ((h.parts.small i (mem_sdiff.mpr ⟨mem_univ _,hi⟩)).trans ht).trans_lt (hg.lower j)
  refine ⟨h.scale,h.base,h.total,?_,?_,?_,?_,?_,?_⟩
  · intro i
    unfold splice
    split
    · exact hg.prime _
    exact h.parts.prime _
  · intro i j
    unfold splice
    split <;> split
    · exact fun he => hg.unique he
    · rename_i _ hj
      exact fun he => False.elim ((hs j hj i).ne he.symm)
    · rename_i hi _
      exact fun he => False.elim ((hs i hi j).ne he)
    exact fun he => h.parts.unique he
  · intro i
    unfold splice
    split
    · exact hl.trans_lt (hg.lower i)
    exact h.parts.lower i
  · intro i hi
    rw [splice,ite_eq_right (mem_sdiff.mp hi).2]
    exact h.parts.small _ hi
  · intro i hi
    rw [splice,ite_eq_left hi]
    exact hg.lower i
  intro i hi
  rw [splice,ite_eq_left hi]
  exact hg.upper i

end
end Frontier.Range
