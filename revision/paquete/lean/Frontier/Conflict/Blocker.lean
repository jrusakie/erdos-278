import Frontier.Conflict.Compute

/-! The two antichains are exact transversals of one another. -/
namespace Frontier.Conflict
open Finset Peel
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {n a b x y : I → ℕ}
variable {G H J C S T U : Edges I} {e : I × I} {i j : I} {d p : ℕ}

def Hits (n : I → ℕ) (G H : Edges I) :=
  ∀ C ⊆ G, Circuit n C → ∃ e ∈ C, e ∈ H

def Tests (n : I → ℕ) (G C : Edges I) :=
  ∀ H ∈ front n G, ∃ e ∈ C, e ∈ H

theorem transversal (hn : ∀ i, 0 < n i) : H ∈ front n G ↔
    Hits n G H ∧ ∀ T ⊆ H, Hits n G T → H ⊆ T := by
  constructor
  · intro h
    obtain ⟨a,_,he⟩ := comes_from (mem_filter.mp h).1
    refine ⟨hits_iff.mp ⟨a,he.subset⟩,?_⟩
    intro T ht hh
    obtain ⟨b,hb⟩ := hits_iff.mpr hh
    exact (minimal hn h (hb.trans ht)).trans hb
  rintro ⟨hh,h⟩
  obtain ⟨a,ha⟩ := hits_iff.mpr hh
  have he := h _ ha (hits_iff.mp ⟨a,Subset.rfl⟩)
  refine (front_iff hn).mpr ⟨⟨a,Subset.antisymm ha he⟩,?_⟩
  exact fun b hb => h _ hb (hits_iff.mp ⟨b,Subset.rfl⟩)

theorem tests_iff (hn : ∀ i, 0 < n i) (h : C ⊆ G) :
    Tests n G C ↔ ¬Possible n C := by
  constructor
  · rintro ht ⟨a,ha⟩
    obtain ⟨H,hH,hh⟩ := under hn G a
    obtain ⟨e,he,hm⟩ := ht H hH
    exact ha e he (mem_outcome.mp (hh hm)).2
  intro hc H hH
  obtain ⟨a,_,he⟩ := comes_from (mem_filter.mp hH).1
  by_contra ht
  exact hc ⟨a,fun e hm hh => ht ⟨e,hm,he.subset (mem_outcome.mpr ⟨h hm,hh⟩)⟩⟩

theorem dual (hn : ∀ i, 0 < n i) (h : C ⊆ G) :
    Circuit n C ↔ Tests n G C ∧ ∀ T ⊆ C, Tests n G T → C ⊆ T :=
  ⟨fun hc => ⟨(tests_iff hn h).mpr hc.1,
     fun T ht hh => hc.2 T ht ((tests_iff hn (ht.trans h)).mp hh)⟩,
   fun hc => ⟨(tests_iff hn h).mp hc.1,
     fun T ht hh => hc.2 T ht ((tests_iff hn (ht.trans h)).mpr hh)⟩⟩

theorem vacuum : core n G = ∅ ↔ Possible n G := by
  constructor
  · intro he
    have hh := (order.mpr (he.subset) : Better n G ∅)
    obtain ⟨a,ha⟩ := hh (fun _ => 0)
    exact ⟨a,fun e h g => notMem_empty e (mem_outcome.mp (ha (mem_outcome.mpr ⟨h,g⟩))).1⟩
  intro hh
  apply eq_empty_of_forall_notMem
  intro e he
  obtain ⟨C,hC,_,hc⟩ := mem_core.mp he
  exact possible_iff.mp hh C hC hc

end
end Frontier.Conflict
