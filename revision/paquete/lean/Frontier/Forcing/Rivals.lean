import Frontier.Forcing.Gaps

/-! No splitting of the pool of closer partitions. A large step removes
a remote rival, a moderate step keeps the distance of a nearby one. -/
namespace Frontier.Forcing
open Finset Barrier
open scoped Classical
noncomputable section

variable {s a b : Finset ℕ} {q : ℕ}

def passage (s a : Finset ℕ) (q : ℕ) :=
  (rivals s a).filter fun b => 2*w q < g s a + g s b

def advance (s : Finset ℕ) (q : ℕ) (b : Finset ℕ) :=
  if w q < g s b then b else insert q s \ b

theorem transfer (ha : a ⊆ s) (hq : q ∉ s) (hw : g s a < 2*w q) :
    rivals (insert q s) a ⊆ (passage s a q).image (advance s q) := by
  intro b hb
  obtain ⟨hb,hpos,hlt⟩ := rival.mp hb
  have move (t : Finset ℕ) (ht : t ⊆ s) : g (insert q s) t = g s t - w q :=
    shift hq ht 1
  rw [move a ha] at hlt
  by_cases hh : q ∈ b
  · let c := insert q s \ b
    have hc : c ⊆ s := by
      intro p hp
      obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
      exact (mem_insert.mp hp).resolve_left (by rintro rfl; contradiction)
    have hg : g (insert q s) c = -g (insert q s) b := (flip hb 1).2
    rw [move c hc] at hg
    refine mem_image.mpr ⟨c,mem_filter.mpr ⟨rival.mpr ⟨hc,by linarith,by linarith⟩,
      by linarith⟩,?_⟩
    rw [advance,ite_eq_right (by linarith : ¬ w q < g s c)]
    exact Finset.sdiff_sdiff_eq_self hb
  · have hc : b ⊆ s := fun p hp =>
      (mem_insert.mp (hb hp)).resolve_left (by rintro rfl; contradiction)
    rw [move b hc] at hpos hlt
    refine mem_image.mpr ⟨b,mem_filter.mpr ⟨rival.mpr ⟨hc,by linarith,by linarith⟩,
      by linarith⟩,?_⟩
    exact ite_eq_left (show w q < g s b by linarith)

theorem no_growth (ha : a ⊆ s) (hq : q ∉ s) (hw : g s a < 2*w q) :
    (rivals (insert q s) a).card ≤ (rivals s a).card :=
  (card_le_card (transfer ha hq hw)).trans
    (card_image_le.trans (card_le_card (filter_subset _ _)))

theorem eliminate (ha : a ⊆ s) (hq : q ∉ s) (hw : 0.81 * g s a < w q)
    (hb : b ∈ rivals s a) (hl : g s b ≤ 0.62 * g s a) :
    (rivals (insert q s) a).card < (rivals s a).card := by
  obtain ⟨_,h₁,h₂⟩ := rival.mp hb
  apply lt_of_le_of_lt (card_le_card (transfer ha hq (by linarith)))
  apply lt_of_le_of_lt card_image_le
  apply card_lt_card
  refine ⟨filter_subset _ _,fun h => ?_⟩
  have ht := (mem_filter.mp (h hb)).2
  linarith

theorem preserve (ha : a ⊆ s) (hq : q ∉ s) (hw : w q < 0.62 * g s a)
    (hb : b ∈ rivals s a) (hl : 0.62 * g s a < g s b) :
    b ∈ rivals (insert q s) a ∧
    g (insert q s) a - g (insert q s) b = g s a - g s b := by
  obtain ⟨hb,_,ht⟩ := rival.mp hb
  have move (t : Finset ℕ) (ht : t ⊆ s) : g (insert q s) t = g s t - w q :=
    shift hq ht 1
  rw [rival,move a ha,move b hb]
  exact ⟨⟨hb.trans (subset_insert _ _),by linarith,by linarith⟩,by ring⟩

end
end Frontier.Forcing
