import Frontier.Compact.Evaluate
import Frontier.Align

/-! The clique polynomial on arbitrary masks, in one fixed period.
Submodularity will be used only for the mask of a real placement. -/
namespace Frontier.Route
open Finset
open scoped Classical
noncomputable section

abbrev Mask (I : Type*) := I → I → Prop
variable {I : Type*}

def graph (n a : I → ℕ) : Mask I := fun i j => a i ≡ a j [MOD (n i).gcd (n j)]

def Clique (F : Mask I) (t : Finset I) := ∀ i ∈ t, ∀ j ∈ t, F i j

variable [Fintype I]

def pieces (I : Type*) [Fintype I] := (univ : Finset I).powerset.filter (·.Nonempty)
def weight (n : I → ℕ) (t : Finset I) : ℤ :=
  (-1:ℤ)^(t.card+1) * ((period n / spanOf n t : ℕ) : ℤ)

def score (n : I → ℕ) (s : Finset I) (F : Mask I) : ℤ :=
  ∑ t ∈ pieces I, if t ⊆ s ∧ Clique F t then weight n t else 0

def covered (n a : I → ℕ) (s : Finset I) := s.biUnion (Compact.mark n univ a)

variable {n a : I → ℕ} {s : Finset I} {i j : I}

theorem actual (hn : ∀ i, 0 < n i) (s : Finset I) (a : I → ℕ) :
    score n s (graph n a) = ((covered n a s).card : ℤ) := by
  let D := s.powerset.filter (·.Nonempty)
  have he : (pieces I).filter (· ⊆ s) = D := by
    ext t
    simp [pieces,D,and_comm]
  unfold score
  simp_rw [ite_and]
  rw [← sum_filter,he,covered,inclusion_exclusion_card_biUnion,← sum_coe_sort D]
  apply sum_congr rfl
  intro t _
  rw [Compact.intersection hn (subset_univ _)]
  by_cases hc : Clique (graph n a) t.val
  · rw [ite_eq_left hc,Compact.term]
    unfold Clique graph at hc
    rw [ite_eq_left hc]
    rfl
  · rw [ite_eq_right hc,Compact.term]
    unfold Clique graph at hc
    rw [ite_eq_right hc,Int.natCast_zero,mul_zero]

theorem submodular (hn : ∀ i, 0 < n i) (a : I → ℕ) (s : Finset I) (hij : i ≠ j) :
    score n s (graph n a) + score n ((s.erase i).erase j) (graph n a) ≤
    score n (s.erase i) (graph n a) + score n (s.erase j) (graph n a) := by
  have he : covered n a s = covered n a (s.erase i) ∪ covered n a (s.erase j) := by
    unfold covered
    rw [← union_biUnion,show s.erase i ∪ s.erase j = s by
      ext k
      simp only [mem_union,mem_erase]
      by_cases h : k=i
      · subst k; simp [hij]
      · simp [h]]
  have hi : covered n a ((s.erase i).erase j) ⊆ covered n a (s.erase i) ∩ covered n a (s.erase j) := by
    intro x hx
    obtain ⟨k,hk,hx⟩ := mem_biUnion.mp hx
    obtain ⟨h₁,h₂⟩ := mem_erase.mp hk
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨k,h₂,hx⟩,mem_biUnion.mpr
      ⟨k,mem_erase.mpr ⟨h₁,(mem_erase.mp h₂).2⟩,hx⟩⟩
  rw [actual hn,actual hn,actual hn,actual hn,he]
  have := card_le_card hi
  have := card_union_add_card_inter (covered n a (s.erase i)) (covered n a (s.erase j))
  omega

end
end Frontier.Route
