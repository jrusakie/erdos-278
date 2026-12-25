import Frontier.Selector.Budget

/-! If the total cost is small, every selector letter has an X
coordinate with almost its entire gate budget there. These coordinates
are necessarily distinct. -/
namespace Frontier.Grid.Scheme
open Finset
open scoped Classical
noncomputable section

variable {F : Scheme} {D : F.Sets} {a : F.Label} {s : ℕ} {t : F.Idx} {b A : ℕ}

theorem mem_opened (h : b ∈ F.opened D a s t) :
    b ∈ D (F.X t) ∧ ∀ l, s = a.tile (F.gate t l) F.S →
      b ≠ a.tile (F.gate t l) (F.X t) := by
  obtain ⟨hb,hk⟩ := mem_sdiff.mp h
  exact ⟨hb, fun l h₁ h₂ =>
    hk (mem_image.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,h₁.symm⟩,h₂.symm⟩)⟩

theorem mem_cold (h : b ∈ F.cold D a s t) :
    b ∈ F.opened D a s t ∧ ∀ j l, b ≠ a.tile (F.edge t j l) (F.X t) := by
  obtain ⟨hb,hk⟩ := mem_sdiff.mp h
  exact ⟨hb, fun j l he => hk (mem_image.mpr ⟨(j,l),mem_univ _,he.symm⟩)⟩

theorem loose_count (h : F.Scale A) (hD : ∀ i, (D i).card = F.sizes i) (hs : s ∈ D F.S)
    (ht : ∀ t, ¬ F.Heavy a A s t) (y : ℕ) :
    A ^ F.m ≤ (F.board.kept D a y).card := by
  let W := F.cells {s} (F.cold D a s) (F.neutral D a)
  have he : Fintype.piFinset W ⊆ F.board.kept D a y := by
    intro z hz
    obtain ⟨hz,hx,hb⟩ := (F.mem_cells _).mp hz
    have hz' := mem_singleton.mp hz
    rw [Board.kept,mem_filter,F.safe]
    constructor
    · apply Fintype.mem_piFinset.mpr
      rintro (⟨⟩|t|⟨j,c⟩)
      · exact hz'.symm ▸ hs
      · exact (mem_opened (mem_cold (hx t)).1).1
      · exact (mem_erase.mp (hb j c)).2
    · refine ⟨?_,?_,?_⟩
      · intro t l he
        exact (mem_opened (mem_cold (hx t)).1).2 l (hz'.symm.trans he)
      · exact fun t j l he => ((mem_cold (hx t)).2 j l he).elim
      · exact fun j _ => (mem_erase.mp (hb j true)).1
  apply le_trans _ (card_le_card he)
  unfold W
  rw [F.product,card_singleton,one_mul]
  have hx : ∏ _i : F.Idx, A = A^F.m := by simp [Idx]
  conv_lhs => rw [← hx, ← mul_one (∏ _i : F.Idx, A)]
  apply Nat.mul_le_mul
  · apply prod_le_prod
    intro t _
    apply le_trans _ (cold_size hD a s t)
    have hh := ht t
    unfold Heavy at hh
    have := h.big
    omega
  · apply Nat.pos_of_ne_zero
    apply prod_ne_zero_iff.mpr
    intro j _
    exact (Nat.mul_pos (h.rpos.trans_le (enough_neutral hD a j true))
      (h.rpos.trans_le (enough_neutral hD a j false))).ne'

theorem occupied (h : F.Scale A) (hD : ∀ i, (D i).card = F.sizes i)
    {d y : ℕ} {u : Vector} (hy : y < d) (hu : 0 < u y)
    (hcost : F.board.cost d u D a < A^F.m) :
    ∃ σ : F.Idx → ℕ, Function.Injective σ ∧ ∀ t, σ t ∈ D F.S ∧ F.Heavy a A (σ t) t := by
  have he : ∀ s : ↥(D F.S), ∃ t, F.Heavy a A s.val t := by
    intro j
    by_contra! h'
    have h₀ := loose_count h hD j.property h' y
    have h₁ : (F.board.kept D a y).card ≤ u y * (F.board.kept D a y).card :=
      Nat.le_mul_of_pos_left _ hu
    exact (not_lt_of_ge ((h₀.trans h₁).trans
      (single_le_sum (f := fun z => u z * (F.board.kept D a z).card)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr hy)))) hcost
  choose f hf using he
  have hi : Function.Injective f := by
    intro i j hij
    have hh := hf i
    rw [hij] at hh
    exact Subtype.ext (Heavy.unique h hh (hf j))
  have hs : (D F.S).card = F.m := hD _
  have hb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,by simp [Idx,hs]⟩
  let e := Equiv.ofBijective f hb
  refine ⟨fun i => (e.symm i).val,
    fun _ _ he => e.symm.injective (Subtype.ext he),fun i => ⟨(e.symm i).property,?_⟩⟩
  have hh : F.Heavy a A (e.symm i).val (e (e.symm i)) := hf _
  rwa [e.apply_symm_apply] at hh

end
end Frontier.Grid.Scheme
