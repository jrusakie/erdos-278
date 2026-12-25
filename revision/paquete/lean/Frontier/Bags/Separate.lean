import Frontier.Bags.Two

/-! Equality in the union bound on any subfamily. -/
namespace Frontier.Bags
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c : I → ℕ} {S A B U V : Finset I}
variable {F K : Finset (Finset I)} {i j : I} {d r p q t h w : ℕ}
open Peel Compact Six

def Clear (n : I → ℕ) (S : Finset I) (a : I → ℕ) :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ Meets n a i j

theorem on_subset {M : I → Finset ℕ} :
    (S.biUnion M).card = ∑ u ∈ S, (M u).card ↔
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (M i) (M j) := by
  have hu : S.biUnion M = univ.biUnion (fun i : ↥S => M i.val) := by
    ext x
    simp
  rw [hu,← S.sum_attach (fun u => (M u).card)]
  change ((univ : Finset ↥S).biUnion (fun i => M i.val)).card =
    ∑ i : ↥S, (M i.val).card ↔ _
  rw [Six.disjoint_iff]
  constructor
  · intro h i hi j hj he
    exact h ⟨i,hi⟩ ⟨j,hj⟩ (fun ha => he (congrArg Subtype.val ha))
  exact fun h i j he => h i.val i.property j.val j.property (fun ha => he (Subtype.ext ha))

theorem bound_clear (hn : ∀ i, 0 < n i) (S : Finset I) (a : I → ℕ) :
    fraction n a S ≤ ∑ i ∈ S, 1/(n i:ℝ) ∧
    (fraction n a S = ∑ i ∈ S, 1/(n i:ℝ) ↔ Clear n S a) := by
  have hp := span_pos hn S
  have hp' : (0:ℝ) < spanOf n S := Nat.cast_pos.mpr hp
  have hs : (∑ i ∈ S, 1/(n i:ℝ)) =
      ((∑ i ∈ S, (mark n S a i).card : ℕ) : ℝ) / spanOf n S := by
    rw [Nat.cast_sum,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [← div_eq_mul_inv,mark_count hn hi]
    exact (Six.part hp (hn i) (dvd_lcm hi)).symm
  rw [hs,fraction,area_union,div_le_div_iff_of_pos_right hp',div_left_inj' hp'.ne',
    Nat.cast_le,Nat.cast_inj,on_subset]
  refine ⟨card_biUnion_le,?_,?_⟩
  · intro h i hi j hj he hm
    exact (not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp (h i hi j hj he)))
      ((mark_meeting hn hi hj).mpr hm)
  intro h i hi j hj he
  exact disjoint_iff_inter_eq_empty.mpr <| not_nonempty_iff_eq_empty.mp
    (fun hm => h i hi j hj he ((mark_meeting hn hi hj).mp hm))

end
end Frontier.Bags
