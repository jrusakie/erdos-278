import Frontier.Anchor.Block

/-! A collision between two anchors leaves an additional free slot.
We may therefore disregard one designated other row in either case. -/
namespace Frontier.Anchor
open Finset Orbit
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
theorem reserve {W : Finset ℕ}
    (h : Block n s d q A) (hj : j ∈ A)
    (ht : i ∈ others n s d q A) (hw : W.card ≤ A.card) (a : I → ℕ) :
    ∃ w ∈ range q \ W, Strong (rest n d)
      (users ((others n s d q A).erase i) a q w) j := by
  have hc : q - A.card ≤ (range q \ W).card := by
    have := card_sdiff_add_card_inter (range q) W
    have := card_le_card (inter_subset_right (s₁:=range q) (s₂:=W))
    have hr := card_range q
    omega
  obtain ⟨V,hV,hv⟩ := exists_subset_card_eq hc
  obtain ⟨w,hm,hu⟩ := distribute (V:=V) a (Nat.zero_lt_of_lt h.large)
    (Subset.trans hV sdiff_subset) (hv.symm ▸ h.wins j hj i ht)
  exact ⟨w,hV hm,hu⟩

theorem target (hp : Private n s d) (h : Block n s d q A)
    (hs : i ∈ s) (hi : q ∣ low n d i) (hj : j ∈ A) (hn : i ≠ j)
    (hc : a i ≡ a j [MOD q]) :
    ∃ w, EmptyAt A a q w ∧
      Strong (rest n d) (users ((others n s d q A).erase i) a q w) j := by
  let W := A.image (fun i => a i % q)
  let B := others n s d q A
  have gone {w : ℕ} (hw : w ∈ range q \ W) : EmptyAt A a q w := by
    obtain ⟨hu,hv⟩ := mem_sdiff.mp hw
    have hl := mem_range.mp hu
    exact ⟨hl,fun k hk he => hv (mem_image.mpr ⟨k,hk,Eq.trans he.symm (Nat.mod_eq_of_lt hl)⟩)⟩
  by_cases ha : i ∈ A
  · by_cases hb : B.Nonempty
    · obtain ⟨k,hk⟩ := hb
      have hw : W.card < A.card := by
        apply lt_of_le_of_ne card_image_le
        exact fun he => hn ((card_image_iff.mp he) ha hj hc)
      have ht : (insert (a k % q) W).card ≤ A.card :=
        (card_insert_le _ _).trans hw
      obtain ⟨w,hw',hd⟩ := reserve h hj hk ht a
      obtain ⟨hm,hc'⟩ := mem_sdiff.mp hw'
      have h₁ : a k % q ≠ w := fun he => hc' (mem_insert.mpr (.inl he.symm))
      have h₂ : i ∉ B := fun he => (mem_filter.mp he).2.2 ha
      have hx : users (B.erase i) a q w = users (B.erase k) a q w := by
        rw [erase_eq_of_notMem h₂]
        ext l
        simp only [users,mem_filter,mem_erase]
        exact ⟨fun h => ⟨⟨by rintro rfl; exact h₁ h.2,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
      exact ⟨w,gone (mem_sdiff.mpr ⟨hm,fun hv => hc' (mem_insert_of_mem hv)⟩),hx.symm ▸ hd⟩
    obtain ⟨w,hw⟩ := outside h a
    refine ⟨w,hw,?_⟩
    have he : others n s d q A = ∅ := not_nonempty_iff_eq_empty.mp hb
    have := hp.large _ (h.subset hj)
    simp [he,users,Strong]
    omega
  obtain ⟨w,hw,hv⟩ := reserve h hj (mem_filter.mpr ⟨hs,hi,ha⟩) (show W.card ≤ A.card from card_image_le) a
  exact ⟨w,gone hw,hv⟩

end
end Frontier.Anchor
