import Frontier.Six.Adaptive

/-! Six blocks suffice. Split each side into halves. The sum of
the two rounded-up half sizes is exactly m+1. -/
namespace Frontier.Six
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {m : ℕ} {n a b x y : I → ℕ}
variable {S T U V : Finset I} {i j u v : I} {B : Finset (Finset I)} {C : List (I → ℕ)}

omit [Fintype I] in
theorem halves (S : Finset I) : ∃ D : Finset (Finset I), D.card ≤ 2 ∧
    (∀ i ∈ S, ∃ U ∈ D, i ∈ U) ∧ (∀ U ∈ D, U.card ≤ (S.card+1)/2) := by
  obtain ⟨A,hA,hc⟩ := exists_subset_card_eq
    (by omega : S.card/2 ≤ S.card)
  refine ⟨{A,S \ A},card_le_two,?_,?_⟩
  · intro i hi
    by_cases h : i ∈ A
    · exact ⟨A,mem_insert_self _ _,h⟩
    exact ⟨_,mem_insert_of_mem (mem_singleton_self _),mem_sdiff.mpr ⟨hi,h⟩⟩
  intro U hu
  rcases mem_insert.mp hu with rfl|hs
  · omega
  rw [mem_singleton.mp hs,card_sdiff_of_subset hA]
  omega

omit [Fintype I] in
theorem cross {A D : Finset (Finset I)} (hi : ∀ i ∈ S, ∃ U ∈ A, i ∈ U)
    (hj : ∀ j ∈ T, ∃ V ∈ D, j ∈ V) (hu : i ∈ S) (hv : j ∈ T) :
    ∃ B ∈ (A ×ˢ D).image (fun z => z.1 ∪ z.2), i ∈ B ∧ j ∈ B := by
  obtain ⟨U,hU,h⟩ := hi _ hu
  obtain ⟨V,hV,k⟩ := hj _ hv
  exact ⟨U ∪ V,mem_image.mpr ⟨(U,V),mem_product.mpr ⟨hU,hV⟩,rfl⟩,
    mem_union_left _ h,mem_union_right _ k⟩

theorem small_cover (h : Shape m n) :
    ∃ D : Finset (Finset I), D.card ≤ 6 ∧ (∀ U ∈ D, U.card ≤ m+1) ∧
      ∀ i j : I, ∃ S ∈ D, i ∈ S ∧ j ∈ S := by
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq
    (show m+1 ≤ (univ : Finset I).card by rw [card_univ,h.size]; omega)
  let T := univ \ S
  have ht : T.card = m := by rw [card_sdiff_of_subset hs,card_univ,h.size,hc]; omega
  obtain ⟨A,hA,ha,h₁⟩ := halves S
  obtain ⟨D,hD,hd,h₂⟩ := halves T
  let E := (A ×ˢ D).image (fun z => z.1 ∪ z.2)
  have he : E.card ≤ 4 := card_image_le.trans (by
    rw [card_product]
    exact Nat.mul_le_mul hA hD)
  refine ⟨insert S (insert T E),?_,?_,?_⟩
  · exact (card_insert_le _ _).trans ((Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right he _)) _).trans (by decide))
  · intro U hu
    rcases mem_insert.mp hu with rfl|hu
    · exact hc.le
    rcases mem_insert.mp hu with rfl|hu
    · exact ht.le.trans (Nat.le_succ _)
    obtain ⟨⟨a,b⟩,hg,rfl⟩ := mem_image.mp hu
    obtain ⟨ha',hb'⟩ := mem_product.mp hg
    refine (card_union_le _ _).trans ((Nat.add_le_add (h₁ _ ha') (h₂ _ hb')).trans ?_)
    omega
  intro i j
  have part (i) : i ∈ S ∨ i ∈ T := by
    by_cases hi : i ∈ S
    · exact Or.inl hi
    exact Or.inr (mem_sdiff.mpr ⟨mem_univ _,hi⟩)
  rcases part i with hi|hi <;> rcases part j with hj|hj
  · exact ⟨S,mem_insert_self _ _,hi,hj⟩
  · obtain ⟨U,hU,hij⟩ := cross ha hd hi hj
    exact ⟨U,mem_insert_of_mem (mem_insert_of_mem hU),hij⟩
  · obtain ⟨U,hU,hij⟩ := cross ha hd hj hi
    exact ⟨U,mem_insert_of_mem (mem_insert_of_mem hU),hij.symm⟩
  exact ⟨T,mem_insert_of_mem (mem_insert_self _ _),hi,hj⟩

def pad (m : ℕ) (S : Finset I) :=
  if h : ∃ U, S ⊆ U ∧ U.card = m+1 then Classical.choose h else S

theorem six (h : Shape m n) : ∃ B : Finset (Finset I), Cover m B ∧ B.card ≤ 6 := by
  obtain ⟨D,hc,hd,hp⟩ := small_cover h
  have hw (S) (hs : S ∈ D) : S ⊆ pad m S ∧ (pad m S).card = m+1 := by
    obtain ⟨U,hU,_,hm⟩ := exists_subsuperset_card_eq (subset_univ S) (hd S hs)
      (by rw [card_univ,h.size]; omega)
    have ht : ∃ V, S ⊆ V ∧ V.card = m+1 := ⟨U,hU,hm⟩
    rw [pad,dite_eq_left ht]
    exact Classical.choose_spec ht
  refine ⟨D.image (pad m),⟨?_,?_⟩,card_image_le.trans hc⟩
  · intro U hu
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hu
    exact (hw S hs).2
  intro i j _
  obtain ⟨S,hs,hi,hj⟩ := hp i j
  exact ⟨pad m S,mem_image_of_mem _ hs,(hw _ hs).1 hi,(hw _ hs).1 hj⟩

end
end Frontier.Six
