import Frontier.Six.Point
import Mathlib.Tactic.Linarith

/-! No three more blocks cover the cross pairs once m is at least 7. -/
namespace Frontier.Six
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {m : ℕ} {n a b x y : I → ℕ}
variable {S T U V : Finset I} {i j u v : I} {B : Finset (Finset I)} {C : List (I → ℕ)}

def rectangle (U V A : Finset I) := (U ∩ A) ×ˢ (V ∩ A)

omit [Fintype I] in
theorem rectangle_bound {A : Finset I} (hh : Disjoint U V) (ha : A.card = m+1) :
    4*(rectangle U V A).card ≤ (m+1)^2 := by
  have he : Disjoint (U ∩ A) (V ∩ A) :=
    hh.mono inter_subset_left inter_subset_left
  have ht := card_le_card (union_subset (inter_subset_right (s₁:=U) (s₂:=A))
    (inter_subset_right (s₁:=V)))
  rw [card_union_of_disjoint he,ha] at ht
  rw [rectangle,card_product]
  refine le_trans ?_ (Nat.pow_le_pow_left ht 2)
  nlinarith only [sq_nonneg (((U ∩ A).card : ℤ) - (V ∩ A).card)]

theorem rectangles (hc : Cover m B) (hu : S ∪ T = univ) :
    (univ \ S) ×ˢ (univ \ T) ⊆ (B \ {S,T}).biUnion (rectangle (univ \ S) (univ \ T)) := by
  rintro ⟨i,j⟩ hij
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  have he : i ≠ j := by
    rintro rfl
    have hh : i ∈ S ∪ T := hu.symm ▸ (mem_univ i)
    exact (mem_union.mp hh).elim (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2
  obtain ⟨A,ha,h₁,h₂⟩ := hc.2 i j he
  refine mem_biUnion.mpr ⟨A,mem_sdiff.mpr ⟨ha,?_⟩,
    mem_product.mpr ⟨mem_inter.mpr ⟨hi,h₁⟩,mem_inter.mpr ⟨hj,h₂⟩⟩⟩
  intro hh
  rcases mem_insert.mp hh with rfl|ht
  · exact (mem_sdiff.mp hi).2 h₁
  rw [mem_singleton.mp ht] at h₂
  exact (mem_sdiff.mp hj).2 h₂

theorem crossing (h : Shape m n) (hc : Cover m B) (hs : S ∈ B) (ht : T ∈ B)
    (hu : S ∪ T = univ) (he : S ≠ T) :
    4*(m*m) ≤ (B.card-2)*(m+1)^2 := by
  let U := univ \ S
  let V := univ \ T
  have hU : U.card = m := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,h.size,hc.1 _ hs]; omega
  have hV : V.card = m := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,h.size,hc.1 _ ht]; omega
  have hh : Disjoint U V := by
    apply disjoint_left.mpr
    intro i hi hj
    have hw : i ∈ S ∪ T := hu.symm ▸ mem_univ i
    exact (mem_union.mp hw).elim (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2
  let D := B \ {S,T}
  have hd : D.card = B.card-2 := by
    rw [card_sdiff_of_subset (insert_subset_iff.mpr ⟨hs,singleton_subset_iff.mpr ht⟩),card_pair he]
  calc
    _ = 4*(U ×ˢ V).card := by rw [card_product,hU,hV]
    _ ≤ 4*(D.biUnion (rectangle U V)).card :=
      Nat.mul_le_mul_left _ (card_le_card (rectangles hc hu))
    _ ≤ 4*(∑ A ∈ D, (rectangle U V A).card) := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ A ∈ D, 4*(rectangle U V A).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _A ∈ D, (m+1)^2 := sum_le_sum fun A ha =>
      rectangle_bound hh (hc.1 _ (mem_sdiff.mp ha).1)
    _ = _ := by rw [sum_const,hd,smul_eq_mul]

theorem need_six (h : Shape m n) (hc : Cover m B) (hm : 7 ≤ m) : 6 ≤ B.card := by
  by_contra ht
  obtain ⟨S,hs,T,hT,he,hu⟩ := two_blocks h hc hm (by omega)
  have hh := (crossing h hc hs hT hu he).trans (Nat.mul_le_mul_right _ (by omega : B.card-2 ≤ 3))
  nlinarith

end
end Frontier.Six
