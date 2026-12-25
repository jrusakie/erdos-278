import Frontier.Scale.Rows
import Frontier.Scale.Bracket

/-! Disjoint prime ranges ensure simultaneous size bounds on
all private factors, without demanding primes in short intervals. -/
namespace Frontier.Scale
open Finset
open scoped Classical
noncomputable section
variable {k t m r : ℕ} {D : Finset ℕ}
structure Factors (k : ℕ) (D : Finset ℕ) (m : ℕ) (p : Rows D m → ℕ) : Prop where
  prime : ∀ i, Nat.Prime (p i)
  unique : Function.Injective p
  lower : ∀ i, 2^(4*k) < p i
  upper : ∀ i, p i ≤ 2^(32*level k)
  small : ∀ i ∈ univ \ longs D m, p i ≤ 2^(8*k)
  big : ∀ i ∈ longs D m, 2^(16*level k) < p i

theorem factors (h : Bracket r k) (hc : short D + m = r) :
    ∃ p, Factors k D m p := by
  have hs : Fintype.card (Rows D m) ≤ 2^(4*k) := by
    rw [size,hc]; exact h.capacity
  have hk := h.start
  have ht := k_le k
  have hm := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4*k ≤ 16*level k)
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8*k ≤ 16*level k)
  obtain ⟨f,hf⟩ := supply (by omega) hs
  obtain ⟨g,hg⟩ := supply (by omega) (hs.trans hm)
  have h₁ (i) : f i ≤ 2^(8*k) := by rw [show 8*k = 2*(4*k) by omega]; exact hf.upper i
  have h₂ (i) : g i ≤ 2^(32*level k) := by
    rw [show 32*level k = 2*(16*level k) by omega]; exact hg.upper i
  have h₃ (i j) : f i < g j := ((h₁ i).trans he).trans_lt (hg.lower j)
  let p (i) := if i ∈ longs D m then g i else f i
  refine ⟨p,?_,?_,?_,?_,?_,?_⟩
  · intro i
    unfold p
    split
    · exact hg.prime _
    exact hf.prime _
  · intro i j
    unfold p
    split <;> split
    · exact fun he => hg.unique he
    · exact fun he => False.elim ((h₃ j i).ne he.symm)
    · exact fun he => False.elim ((h₃ i j).ne he)
    exact fun he => hf.unique he
  · intro i
    unfold p
    split
    · exact hm.trans_lt (hg.lower i)
    exact hf.lower i
  · intro i
    unfold p
    split
    · exact h₂ i
    exact (h₃ i i).le.trans (h₂ i)
  · intro i hi
    rw [show p i = f i from ite_eq_right (mem_sdiff.mp hi).2]
    exact h₁ _
  intro i hi
  rw [show p i = g i from ite_eq_left hi]
  exact hg.lower i

end
end Frontier.Scale
