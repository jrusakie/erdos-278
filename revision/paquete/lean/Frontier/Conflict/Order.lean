import Frontier.Conflict.Circuits

/-! Exact substitution after optimizing all unassigned columns. -/
namespace Frontier.Conflict
open Finset Peel
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {n a b x y : I → ℕ}
variable {G H J C S T U : Edges I} {e : I × I} {i j : I} {d p : ℕ}

theorem can_avoid :
    (∃ b, outcome n G b ⊆ T) ↔ Possible n (G \ T) := by
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b,fun e he hm => (mem_sdiff.mp he).2 (hb (mem_outcome.mpr ⟨(mem_sdiff.mp he).1,hm⟩))⟩
  rintro ⟨b,hb⟩
  refine ⟨b,?_⟩
  intro e he
  by_contra ht
  exact hb e (mem_sdiff.mpr ⟨(mem_outcome.mp he).1,ht⟩) (mem_outcome.mp he).2

theorem hits_iff : (∃ b, outcome n G b ⊆ T) ↔
    ∀ C ⊆ G, Circuit n C → ∃ e ∈ C, e ∈ T := by
  rw [can_avoid,possible_iff]
  constructor
  · intro h C hc hm
    by_contra ht
    exact h C (fun e he => mem_sdiff.mpr ⟨hc he,fun hh => ht ⟨e,he,hh⟩⟩) hm
  intro h C hc hm
  obtain ⟨e,he,ht⟩ := h C (hc.trans sdiff_subset) hm
  exact (mem_sdiff.mp (hc he)).2 ht

theorem order : Better n G H ↔ core n G ⊆ H := by
  constructor
  · intro h e he
    obtain ⟨C,hC,he,hc⟩ := mem_core.mp he
    suffices ¬Possible n (C ∩ H) from (mem_inter.mp (hc.2 _ inter_subset_left this he)).2
    rintro ⟨a,ha⟩
    obtain ⟨b,hb⟩ := h a
    refine hc.1 ⟨b,?_⟩
    intro f hf hm
    have hh := mem_outcome.mp (hb (mem_outcome.mpr ⟨hC hf,hm⟩))
    exact ha f (mem_inter.mpr ⟨hf,hh.1⟩) hh.2
  intro h a
  apply hits_iff.mpr
  intro C hc hm
  by_contra ht
  exact hm.1 ⟨a,fun e he hh => ht ⟨e,he,mem_outcome.mpr ⟨h (inside hm hc he),hh⟩⟩⟩

theorem compare : Better n G H ↔ core n G ⊆ core n H := by
  refine ⟨?_,fun h => order.mpr (h.trans (within _ _))⟩
  intro h e he
  obtain ⟨C,hC,he,hc⟩ := mem_core.mp he
  exact inside hc ((inside hc hC).trans (order.mp h)) he

theorem exact : Better n G H ∧ Better n H G ↔ core n G = core n H := by
  rw [compare,compare]
  exact ⟨fun h => Subset.antisymm h.1 h.2,fun h => ⟨h.subset,h.symm.subset⟩⟩

theorem least (n : I → ℕ) (G : Edges I) :
    core n (core n G) = core n G ∧ ∀ H, core n H = core n G → core n G ⊆ H := by
  refine ⟨Subset.antisymm (within _ _) (compare.mp (order.mpr Subset.rfl)),?_⟩
  intro H h
  rw [← h]
  exact within _ _

theorem intersect (n : I → ℕ) (G J : Edges I) :
    core n (G ∩ J) = core n (core n G ∩ J) := by
  apply Subset.antisymm _ (mono _ (inter_subset_inter (within _ _) Subset.rfl))
  apply compare.mp
  apply order.mpr
  exact subset_inter (mono n inter_subset_left) ((within _ _).trans inter_subset_right)

theorem context (h : Better n G H) (J : Edges I) : Better n (G ∩ J) (H ∩ J) := by
  apply order.mpr
  exact subset_inter ((mono n inter_subset_left).trans (order.mp h))
    ((within _ _).trans inter_subset_right)

end
end Frontier.Conflict
