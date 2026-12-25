import Frontier.Forcing.Essential

/-! Exact menu size for every independent prefix and distinct continuations. -/
namespace Frontier.Forcing
open Finset Barrier
open scoped Classical
noncomputable section

def Universal (c : Finset ℕ) (U : Finset Vector) :=
  (∀ u ∈ U, ∃ y, profile row c 2 y = u) ∧
  ∀ x, DistinctTailLe (spanOf row c) 2 (↑U) (profile row c 2 x)

variable {c : Finset ℕ} {U : Finset Vector}

theorem lower_universal (hi : Independent c) (hc : c.Nonempty) (h : Universal c U) :
    2^(c.card-1) ≤ U.card := by
  let f (v : Vector) := if hv : v ∈ U then (h.1 v hv).choose else fun _ => 0
  have hf (v : Vector) (hv : v ∈ U) : profile row c 2 (f v) = v := by
    unfold f
    rw [dite_eq_left hv]
    exact (h.1 v hv).choose_spec
  let V := U.image f
  have he : c.powerset ⊆ shapes c V := by
    intro a ha
    have hh := first_side (mem_powerset.mp ha)
    obtain ⟨y,hy,hy'⟩ := (essential hi hc (U := (↑U)) h.1).mp (h.2 (assignment a))
    let v := profile row c 2 y
    have ht : cut c (f v) 0 = cut c y 0 := by
      apply cut_below hi hc
      rw [hf v hy]
      exact Below.refl 2 _
    have ht' : cut c (f v) 1 = cut c y 1 := by
      have hh := congrArg (fun a => c \ a) ht
      rw [cut_complement _ _ (by decide : 0 < 2),cut_complement _ _ (by decide : 0 < 2)] at hh
      exact hh
    rcases hy' with h₁|h₁
    · exact mem_union_left _ (mem_image.mpr ⟨f v,mem_image_of_mem _ hy,ht.trans (h₁.trans hh)⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨f v,mem_image_of_mem _ hy,ht'.trans (h₁.trans hh)⟩)
  have hl := (card_le_card he).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans (card_image_le (s := U)))
      (card_image_le.trans (card_image_le (s := U)))))
  rw [card_powerset,show 2^c.card = 2^(c.card-1)*2 by
    rw [← pow_succ,Nat.sub_add_cancel (card_pos.mpr hc)]] at hl
  omega

theorem upper_universal (hi : Independent c) (hc : c.Nonempty) :
    ∃ U, Universal c U ∧ U.card ≤ 2^(c.card-1) := by
  obtain ⟨p,hp⟩ := hc
  let U := (c.erase p).powerset.image (fun a => profile row c 2 (assignment a))
  have hr : ∀ u ∈ U, ∃ y, profile row c 2 y = u := by
    intro u hu
    obtain ⟨a,_,rfl⟩ := mem_image.mp hu
    exact ⟨assignment a,rfl⟩
  refine ⟨U,⟨hr,fun x => (essential hi ⟨p,hp⟩ (U := (↑U)) hr).mpr ?_⟩,?_⟩
  · let z := 1-x p%2
    have hz : z < 2 := by dsimp [z]; omega
    let a := cut c x z
    have ha : a ⊆ c.erase p := by
      intro i hi
      obtain ⟨hic,he⟩ := mem_filter.mp hi
      exact mem_erase.mpr ⟨by rintro rfl; dsimp [z] at he; omega,hic⟩
    refine ⟨assignment a,mem_image_of_mem _ (mem_powerset.mpr ha),?_⟩
    have h₀ : cut c (assignment a) 0 = cut c x z := first_side (ha.trans (erase_subset _ _))
    rcases (show z=0 ∨ z=1 by omega) with he|he
    · exact .inl (he ▸ h₀)
    · right
      rw [← show c \ cut c (assignment a) 0 = cut c (assignment a) 1 from
        cut_complement _ _ (by decide : 0 < 2),h₀,he]
      exact cut_complement _ _ (by decide : 1 < 2)
  · rw [← card_erase_of_mem hp,← card_powerset]
    exact card_image_le

theorem exact_menu (hi : Independent c) (hc : c.Nonempty) :
    (∃ U, Universal c U ∧ U.card = 2^(c.card-1)) ∧
    (∀ U, Universal c U → 2^(c.card-1) ≤ U.card) := by
  obtain ⟨U,h,hl⟩ := upper_universal hi hc
  exact ⟨⟨U,h,le_antisymm hl (lower_universal hi hc h)⟩,fun _ => lower_universal hi hc⟩

end
end Frontier.Forcing
