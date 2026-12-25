import Frontier.Distinct.Balance

/-! Extra charges from duplicate observations are uniformly small.
The restored product is supermodular on disjoint subsets. -/
namespace Frontier.Detection
open Finset
open scoped Classical
noncomputable section

variable {C : Type} [DecidableEq C] [Fintype C]
variable {p a : C → ℕ} {d y : ℕ} {B : Panel C}

theorem super_pair {w x y z : ℕ} (hw : 0 < w) (hx : w ≤ x) (hy : w ≤ y)
    (hz : x*y = z*w) : x+y ≤ z+w := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hx
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hy
  apply Nat.le_of_mul_le_mul_right _ hw
  calc
    _ ≤ (w+i + (w+j)) * w + i*j := by simp
    _ = (w+i)*(w+j) + w*w := by ring
    _ = _ := by rw [hz,add_mul]

theorem super (hp : ∀ i, 1 < p i) (a : C → ℕ) (y : ℕ) {s t : Finset C} (h : Disjoint s t) :
    restored p a y s + restored p a y t ≤ restored p a y (s ∪ t) + weight p a y := by
  have he (r : Finset C) : weight p a y ≤ restored p a y r := by
    apply prod_le_prod
    intro i _
    split
    · exact letter_le _ _ _ _
    · exact le_rfl
  apply super_pair (weight_pos hp _ _) (he _) (he _)
  rw [restored,restored,restored,weight,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ s
  · have hh : i ∉ t := fun ht => disjoint_left.mp h hi ht
    simp [hi,hh]
  · simp only [hi,ite_false,mem_union,false_or]
    split <;> exact mul_comm _ _

theorem discount_union (hp : ∀ i, 1 < p i) (a : C → ℕ) (y : ℕ) (W : Atom → Finset C)
    (s : Test) (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (W i) (W j)) :
    ∑ i ∈ s, restored p a y (W i) ≤
      restored p a y (s.biUnion W) + s.card * weight p a y := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Nat.zero_le _
  | @insert i s hi ih =>
    have hh : Disjoint (W i) (s.biUnion W) := by
      apply disjoint_left.mpr
      intro c hc h'
      obtain ⟨j,hj,hje⟩ := mem_biUnion.mp h'
      exact disjoint_left.mp (h i (mem_insert_self _ _) j (mem_insert_of_mem hj)
        (fun he => hi (he ▸ hj))) hc hje
    have hu := super hp a y hh
    specialize ih (fun i hii j hj => h i (mem_insert_of_mem hii) j (mem_insert_of_mem hj))
    rw [sum_insert hi,biUnion_insert,card_insert_of_notMem hi,add_mul,one_mul]
    omega

def cell (e y : ℕ) : Atom := (e,y%e)
def move (b : Ink) (j : Atom) := cell j.1 (b j)
def sources (B : Panel C) (b : Ink) (e y : ℕ) := B.rows.filter fun j => move b j = cell e y
def seen (B : Panel C) (b : Ink) (e y : ℕ) := cell e y ∈ B.rows.image (move b)

omit [DecidableEq C] [Fintype C] in
theorem source_dvd {b : Ink} {e y : ℕ} {j : Atom} (h : j ∈ sources B b e y) : j.1 = e :=
  congrArg Prod.fst (mem_filter.mp h).2

theorem excess (hp : ∀ i, 1 < p i) (hB : B.Valid d) (a : C → ℕ) (b : Ink) (e y : ℕ) :
    ∑ j ∈ sources B b e y, restored p a y (B.watch j) ≤
      (if seen B b e y then size p else 0) + B.rows.card * weight p a y := by
  by_cases he : seen B b e y
  · rw [ite_eq_left he]
    apply le_trans (discount_union hp a y B.watch _ ?_)
    · exact Nat.add_le_add (restored_le _ _ _ _) (Nat.mul_le_mul_right _
        (card_le_card (filter_subset _ _)))
    intro i hi j hj
    exact hB.2.2 i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
      ((source_dvd hi).trans (source_dvd hj).symm)
  · have hs : sources B b e y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact he (mem_image.mpr ⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2⟩)
    rw [hs,sum_empty]
    exact Nat.zero_le _

end
end Frontier.Detection
