import Frontier.Six.Adaptive

/-! With at most five blocks some point is covered at most twice.
The two blocks through it would have to split all other points. -/
namespace Frontier.Six
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {m : ℕ} {n a b x y : I → ℕ}
variable {S T U V : Finset I} {i j u v : I} {B : Finset (Finset I)} {C : List (I → ℕ)}

def through (B : Finset (Finset I)) (i : I) := B.filter (fun S => i ∈ S)

theorem incidences (hc : Cover m B) : ∑ i, (through B i).card = B.card*(m+1) := by
  simp only [through,card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _S ∈ B, (m+1) := by
      apply sum_congr rfl
      intro S hs
      rw [← card_filter,filter_mem_eq_inter,univ_inter,hc.1 S hs]
    _ = _ := by rw [sum_const,smul_eq_mul]

theorem point (h : Shape m n) (hc : Cover m B) (hm : 7 ≤ m) (hb : B.card ≤ 5) :
    ∃ i, (through B i).card ≤ 2 := by
  by_contra ht
  have hh (i : I) (_ : i ∈ univ) : 3 ≤ (through B i).card :=
    Nat.lt_of_not_ge (fun he => ht ⟨i,he⟩)
  have he := (sum_le_sum hh).trans_eq (incidences hc)
  rw [sum_const,card_univ,h.size,smul_eq_mul] at he
  have := he.trans (Nat.mul_le_mul_right _ hb)
  omega

theorem point_union (h : Shape m n) (hc : Cover m B) (i : I) :
    (through B i).biUnion id = univ := by
  apply eq_univ_of_forall
  intro j
  by_cases he : i = j
  · subst j
    have := h.positive
    obtain ⟨k,hk⟩ := Fintype.exists_ne_of_one_lt_card (α:=I) (by rw [h.size]; omega) i
    obtain ⟨S,hs,hi,_⟩ := hc.2 i k hk.symm
    exact mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨hs,hi⟩,hi⟩
  obtain ⟨S,hs,hi,hj⟩ := hc.2 i j he
  exact mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨hs,hi⟩,hj⟩

theorem point_two (h : Shape m n) (hc : Cover m B) (i : I) : 2 ≤ (through B i).card := by
  have he : (2*m+1) ≤ (through B i).card*(m+1) := by
    calc
      _ = ((through B i).biUnion id).card := by rw [point_union h hc,card_univ,h.size]
      _ ≤ ∑ S ∈ through B i, S.card := card_biUnion_le
      _ = ∑ _S ∈ through B i, (m+1) :=
        sum_congr rfl (fun S hs => hc.1 S (mem_filter.mp hs).1)
      _ = _ := by rw [sum_const,smul_eq_mul]
  have := h.positive
  by_contra ht
  have hu := he.trans (Nat.mul_le_mul_right _ (by omega : (through B i).card ≤ 1))
  omega

theorem two_blocks (h : Shape m n) (hc : Cover m B) (hm : 7 ≤ m) (hb : B.card ≤ 5) :
    ∃ S ∈ B, ∃ T ∈ B, S ≠ T ∧ S ∪ T = univ := by
  obtain ⟨i,hi⟩ := point h hc hm hb
  obtain ⟨S,T,he,ht⟩ := card_eq_two.mp (le_antisymm hi (point_two h hc i))
  have hs : S ∈ through B i := ht.symm ▸ (mem_insert_self _ _)
  have hv : T ∈ through B i := ht.symm ▸ (mem_insert_of_mem (mem_singleton_self _))
  have hu := point_union h hc i
  rw [ht] at hu
  exact ⟨S,(mem_filter.mp hs).1,T,(mem_filter.mp hv).1,he,by simpa using hu⟩

end
end Frontier.Six
