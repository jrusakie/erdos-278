import Frontier.Conflict.Order

/-! No optimization, unbounded quantifier over residues, or generation
of the circuit family is needed in the definition of compute. -/
namespace Frontier.Conflict
open Finset Peel
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {n a b x y : I → ℕ}
variable {G H J C S T U : Edges I} {e : I × I} {i j : I} {d p : ℕ}

def restrict (n : I → ℕ) (G : Edges I) :=
  (Peel.basis n).image (fun F => G ∩ F)

def front (n : I → ℕ) (G : Edges I) :=
  (restrict n G).filter fun F => ∀ H ∈ restrict n G, H ⊆ F → F ⊆ H

def compute (n : I → ℕ) (G : Edges I) := (front n G).biUnion id

theorem comes_from (h : H ∈ restrict n G) : ∃ a ∈ Peel.menu n, outcome n G a = H := by
  obtain ⟨F,hF,rfl⟩ := mem_image.mp h
  refine ⟨lookup n F,List.mem_map.mpr ⟨F,mem_toList.mpr hF,rfl⟩,?_⟩
  rw [outcome,(lookup_spec hF).2]

theorem under (hn : ∀ i, 0 < n i) (G : Edges I) (a : I → ℕ) :
    ∃ H ∈ front n G, H ⊆ outcome n G a := by
  let V := (restrict n G).filter fun H => H ⊆ outcome n G a
  obtain ⟨B,hB,hb⟩ := Peel.below hn a
  have hh : G ∩ B ∈ V := mem_filter.mpr ⟨mem_image.mpr ⟨B,hB,rfl⟩,
    inter_subset_inter Subset.rfl hb⟩
  obtain ⟨H,hH,hm⟩ := exists_min_image V Finset.card ⟨_,hh⟩
  obtain ⟨hr,hs⟩ := mem_filter.mp hH
  refine ⟨H,mem_filter.mpr ⟨hr,?_⟩,hs⟩
  intro F hf ht
  exact (eq_of_subset_of_card_le ht (hm F (mem_filter.mpr ⟨hf,ht.trans hs⟩))).symm.subset

theorem minimal (hn : ∀ i, 0 < n i) (h : H ∈ front n G) (ht : outcome n G a ⊆ H) :
    H ⊆ outcome n G a := by
  obtain ⟨F,hF,hf⟩ := under hn G a
  exact ((mem_filter.mp h).2 _ (mem_filter.mp hF).1 (hf.trans ht)).trans hf

theorem front_iff (hn : ∀ i, 0 < n i) : H ∈ front n G ↔
    (∃ a, outcome n G a = H) ∧ (∀ b, outcome n G b ⊆ H → H ⊆ outcome n G b) := by
  constructor
  · intro h
    obtain ⟨a,_,he⟩ := comes_from (mem_filter.mp h).1
    exact ⟨⟨a,he⟩,fun _ => minimal hn h⟩
  rintro ⟨⟨a,rfl⟩,hh⟩
  obtain ⟨F,hF,hf⟩ := under hn G a
  obtain ⟨b,_,he⟩ := comes_from (mem_filter.mp hF).1
  rwa [Subset.antisymm ((hh b (he.subset.trans hf)).trans he.subset) hf]

theorem computed (hn : ∀ i, 0 < n i) (G : Edges I) : compute n G = core n G := by
  apply Subset.antisymm
  · intro e he
    obtain ⟨H,hH,he⟩ := mem_biUnion.mp he
    obtain ⟨a,_,ha⟩ := comes_from (mem_filter.mp hH).1
    have hh : Better n G (core n G) := order.mpr Subset.rfl
    obtain ⟨b,hb⟩ := hh a
    have ht : outcome n (core n G) a ⊆ H :=
      (inter_subset_inter (within n G) Subset.rfl).trans ha.subset
    exact (mem_outcome.mp (hb (minimal hn hH (hb.trans ht) he))).1
  apply order.mp
  intro a
  obtain ⟨H,hH,h⟩ := under hn G a
  obtain ⟨b,_,hb⟩ := comes_from (mem_filter.mp hH).1
  refine ⟨b,?_⟩
  intro e he
  have hh := hb.subset he
  exact mem_outcome.mpr ⟨mem_biUnion.mpr ⟨H,hH,hh⟩,(mem_outcome.mp (h hh)).2⟩

theorem small (hn : ∀ i, 0 < n i) (G : Edges I) :
    (front n G).card ≤ (Peel.basis n).card ∧
    (Peel.basis n).card ≤ 2^capBits (Fintype.card I) := by
  have h := shortest hn
  refine ⟨(card_le_card (filter_subset _ _)).trans card_image_le,?_⟩
  rw [← minimum_size]
  exact h.2.2.1.trans h.2.2.2

end
end Frontier.Conflict
