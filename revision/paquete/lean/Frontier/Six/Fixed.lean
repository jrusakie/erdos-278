import Frontier.Six.Key

/-! A substitute fixed separately for each input prefix, before its
eventual query or its remaining digits have been specified. -/
namespace Frontier.Six
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {m : ℕ} {n a b x y : I → ℕ}
variable {S T U V : Finset I} {i j u v : I} {B : Finset (Finset I)} {C : List (I → ℕ)}

def Fixed (n : I → ℕ) (C : List (I → ℕ)) :=
  ∀ y, ∃ x ∈ C, Conflict.Scores n 2 x y

def allSides (m : ℕ) (I : Type*) [Fintype I] :=
  ((univ : Finset I).powersetCard (m+1)).toList.map side

theorem fixed_iff (h : Shape m n) : Fixed n C ↔
    (univ : Finset I).powersetCard (m+1) ⊆ C.toFinset.image (major m) := by
  constructor
  · intro hf S hs
    have hc := (mem_powersetCard.mp hs).2
    obtain ⟨x,hx,he⟩ := hf (side S)
    have ht := (replacement h).mp (Conflict.necessary h.pos (Conflict.pairs he))
    rw [side_major hc] at ht
    have := big h x
    exact mem_image.mpr ⟨x,List.mem_toFinset.mpr hx,eq_of_subset_of_card_le ht (by omega)⟩
  intro hh y
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq (big h y)
  have he := hh (mem_powersetCard.mpr ⟨subset_univ S,hc⟩)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  exact ⟨x,List.mem_toFinset.mp hx,Conflict.sufficient h.pos ((replacement h).mpr hs)⟩

theorem fixed_minimum (h : Shape m n) :
    Fixed n (allSides m I) ∧ (allSides m I).length = (2*m+1).choose (m+1) ∧
    ∀ C, Fixed n C → (2*m+1).choose (m+1) ≤ C.length := by
  refine ⟨(fixed_iff h).mpr ?_,?_,?_⟩
  · intro S hs
    exact mem_image.mpr ⟨side S,List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨S,mem_toList.mpr hs,rfl⟩),side_major (mem_powersetCard.mp hs).2⟩
  · rw [allSides,List.length_map,length_toList,card_powersetCard,card_univ,h.size]
  intro C hc
  have ht := card_le_card ((fixed_iff h).mp hc)
  rw [card_powersetCard,card_univ,h.size] at ht
  exact ht.trans (card_image_le.trans (List.toFinset_card_le _))

end
end Frontier.Six
