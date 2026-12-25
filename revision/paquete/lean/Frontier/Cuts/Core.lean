import Frontier.Cuts.TwoCore

/-! No graph restriction apart from minimum degree at nonisolated
vertices is implicit when exploiting a small decomposition width. -/
namespace Frontier.Cuts
open Finset Six Compact Peel
open scoped Classical
noncomputable section

variable {r N B : ℕ} {F : Fin r → Fin r → Prop} {n a b : Fin r → ℕ}
variable {i j k : Fin r} {e : Fin r × Fin r}
open Sieve
variable {G : Edges (Fin r)} {q : Fin r × Fin r → ℕ}

theorem core (hq : Scale.Supply (floorSize r) q) (hf : ∀ i j, F i j → F j i) :
    let n := shift (seed F q)
    IsGreatest {G | Simple G ∧ G ⊆ edges F ∧ Dense G} (net n) := by
  let n := shift (seed F q)
  have ht := (construct hq hf).1
  have hs : Simple (net n) := (stable ht.live).1
  have hh : net n ⊆ edges F := by
    rintro ⟨i,j⟩ he
    obtain ⟨hne,hk⟩ := hs _ _ he
    refine mem_edges.mpr ⟨hne,?_⟩
    rcases le_total i j with hi|hi
    · exact avoid hq hf hi he
    exact hf _ _ (avoid hq hf hi hk)
  refine ⟨⟨hs,hh,retained ht hh⟩,?_⟩
  rintro G ⟨hG,hg,hd⟩
  exact survives ht hG hg hd

theorem realizes (hf : ∀ i j, F i j → F j i) (hd : Dense (edges F)) :
    ∃ n N B, Model F n N B ∧ Scale.bits n ≤ lengthBound r ∧ net n = edges F := by
  have hc : Fintype.card (Fin r × Fin r) ≤ 2^floorSize r := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact (floor_bounds r).2.1
  obtain ⟨q,hq⟩ := Scale.supply (floor_bounds r).1 hc
  obtain ⟨h,hl⟩ := construct hq hf
  have hm := core hq hf
  refine ⟨_,_,_,h,hl,Subset.antisymm hm.1.2.1 (hm.2 ⟨?_,Subset.rfl,hd⟩)⟩
  intro i j he
  obtain ⟨hi,hj⟩ := mem_edges.mp he
  exact ⟨hi,mem_edges.mpr ⟨hi.symm,hf _ _ hj⟩⟩

end
end Frontier.Cuts
