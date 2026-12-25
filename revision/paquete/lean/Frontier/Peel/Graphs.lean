import Frontier.Peel.Criterion
import Frontier.Abundant.Minimal

/-! Drop all nonminimal graphs, keeping one key per minimal graph.
All keys and comparisons here are calculated from the trial list. -/
namespace Frontier.Peel
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I]

def graph (n a : I → ℕ) :=
  (univ : Edges I).filter fun e => a e.1 ≡ a e.2 [MOD (n e.1).gcd (n e.2)]

def keys (n : I → ℕ) := (trials n).toFinset.image (graph n)

def basis (n : I → ℕ) :=
  (keys n).filter fun g => ∀ h ∈ keys n, h ⊆ g → g ⊆ h

variable {n a b : I → ℕ} {C : List (I → ℕ)} {f g : Edges I}

theorem mem_graph (n a : I → ℕ) (i j : I) :
    (i,j) ∈ graph n a ↔ a i ≡ a j [MOD (n i).gcd (n j)] := by
  simp [graph]

theorem sub : graph n b ⊆ graph n a ↔ Compact.Nested n univ b a := by
  constructor
  · intro h i _ j _ he
    exact (mem_graph _ _ _ _).mp (h ((mem_graph _ _ _ _).mpr he))
  · rintro h ⟨i,j⟩ he
    exact (mem_graph _ _ _ _).mpr (h i (mem_univ i) j (mem_univ j) ((mem_graph _ _ _ _).mp he))

theorem below (hn : ∀ i, 0 < n i) (a : I → ℕ) :
    ∃ g ∈ basis n, g ⊆ graph n a := by
  let V := (keys n).filter fun g => g ⊆ graph n a
  obtain ⟨b,hb,hs⟩ := trials_cover hn a
  have hb' : graph n b ∈ V := mem_filter.mpr
    ⟨mem_image.mpr ⟨b,List.mem_toFinset.mpr hb,rfl⟩,sub.mpr hs⟩
  obtain ⟨g,hg,hm⟩ := exists_min_image V Finset.card ⟨_,hb'⟩
  obtain ⟨hu,he⟩ := mem_filter.mp hg
  refine ⟨g,mem_filter.mpr ⟨hu,?_⟩,he⟩
  intro f hf hs
  have hh := hm f (mem_filter.mpr ⟨hf,hs.trans he⟩)
  exact (eq_of_subset_of_card_le hs hh).symm.subset

theorem identified (hn : ∀ i, 0 < n i) (a : I → ℕ) :
    graph n a ∈ basis n ↔ Abundant.Minimal n univ a := by
  constructor
  · intro h b hb
    obtain ⟨g,hg,he⟩ := below hn b
    exact sub.mp (((mem_filter.mp h).2 g (mem_filter.mp hg).1
      (he.trans (sub.mpr hb))).trans he)
  · intro h
    obtain ⟨g,hg,he⟩ := below hn a
    obtain ⟨b,_,rfl⟩ := mem_image.mp (mem_filter.mp hg).1
    rwa [Subset.antisymm (sub.mpr (h b (sub.mp he))) he]

theorem represented (hn : ∀ i, 0 < n i) (C : List (I → ℕ)) :
    Dominates n C ↔ basis n ⊆ C.toFinset.image (graph n) := by
  constructor
  · intro h g hg
    obtain ⟨a,_,rfl⟩ := mem_image.mp (mem_filter.mp hg).1
    obtain ⟨b,hb,he⟩ := h a
    have hh := (identified hn a).mp hg b he
    exact mem_image.mpr ⟨b,List.mem_toFinset.mpr hb,Subset.antisymm (sub.mpr he) (sub.mpr hh)⟩
  · intro h a
    obtain ⟨g,hg,he⟩ := below hn a
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (h hg)
    exact ⟨b,List.mem_toFinset.mp hb,sub.mp he⟩

end
end Frontier.Peel
