import Frontier.Six.Collision

/-! Equality in the cost of one forced meeting. No sign estimate
on a truncated inclusion-exclusion sum is required. -/
namespace Frontier.Six
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {m : ℕ} {n a b x y : I → ℕ}
variable {S T U V : Finset I} {i j u v : I} {B : Finset (Finset I)} {C : List (I → ℕ)}
variable {M : I → Finset ℕ}

theorem disjoint_iff :
    (univ.biUnion M).card = ∑ u, (M u).card ↔ ∀ i j, i ≠ j → Disjoint (M i) (M j) := by
  constructor
  · intro h i j hij
    let V := (univ : Finset I).erase i
    have hu : M i ∪ V.biUnion M = univ.biUnion M := by
      rw [← biUnion_insert,show insert i V = univ from insert_erase (mem_univ i)]
    have hh := card_union_add_card_inter (M i) (V.biUnion M)
    have ht := sum_erase_add _ (fun u => (M u).card) (mem_univ i)
    have hv : (V.biUnion M).card ≤ ∑ u ∈ V, (M u).card := card_biUnion_le
    rw [hu,h] at hh
    change (∑ u ∈ V, (M u).card) + _ = _ at ht
    have he : (M i ∩ V.biUnion M).card = 0 := by omega
    apply disjoint_left.mpr
    intro x hx hy
    have hm : x ∈ V.biUnion M :=
      mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨hij.symm,mem_univ _⟩,hy⟩
    exact (card_pos.mpr (show (M i ∩ V.biUnion M).Nonempty from
      ⟨x,mem_inter.mpr ⟨hx,hm⟩⟩)).ne' he
  intro h
  exact card_biUnion fun i _ j _ he => h i j he

def remove (M : I → Finset ℕ) (i j k : I) := if k=i then M i \ M j else M k

theorem same_union (M : I → Finset ℕ) (he : i ≠ j) :
    univ.biUnion (remove M i j) = univ.biUnion M := by
  ext x
  constructor
  · intro h
    obtain ⟨k,hk,hx⟩ := mem_biUnion.mp h
    refine mem_biUnion.mpr ⟨k,hk,?_⟩
    by_cases hh : k=i
    · subst k
      rw [remove,ite_eq_left rfl] at hx
      exact (mem_sdiff.mp hx).1
    rwa [remove,ite_eq_right hh] at hx
  intro h
  obtain ⟨k,hk,hx⟩ := mem_biUnion.mp h
  by_cases hh : k=i
  · subst k
    by_cases hy : x ∈ M j
    · exact mem_biUnion.mpr ⟨j,mem_univ _,by rwa [remove,ite_eq_right he.symm]⟩
    exact mem_biUnion.mpr ⟨i,hk,by rw [remove,ite_eq_left rfl]; exact mem_sdiff.mpr ⟨hx,hy⟩⟩
  exact mem_biUnion.mpr ⟨k,hk,by rwa [remove,ite_eq_right hh]⟩

theorem total (M : I → Finset ℕ) (i j : I) :
    (∑ k, (remove M i j k).card) + (M i ∩ M j).card = ∑ k, (M k).card := by
  have he (k : I) (_ : k ∈ univ) : (remove M i j k).card +
      (if k=i then (M i ∩ M j).card else 0) = (M k).card := by
    by_cases hh : k=i
    · subst k
      rw [remove,ite_eq_left rfl,ite_eq_left rfl]
      exact card_sdiff_add_card_inter _ _
    rw [remove,ite_eq_right hh,ite_eq_right hh,add_zero]
  have hs := sum_congr rfl he
  rwa [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ i)] at hs

theorem forced_cost (he : i ≠ j) (M : I → Finset ℕ) :
    (univ.biUnion M).card + (M i ∩ M j).card ≤ ∑ k, (M k).card ∧
    ((univ.biUnion M).card + (M i ∩ M j).card = ∑ k, (M k).card ↔
      ∀ u v, u ≠ v → Disjoint (remove M i j u) (remove M i j v)) := by
  rw [← same_union M he,← total M i j,add_le_add_iff_right,add_left_inj,disjoint_iff]
  exact ⟨card_biUnion_le,Iff.rfl⟩

end
end Frontier.Six
