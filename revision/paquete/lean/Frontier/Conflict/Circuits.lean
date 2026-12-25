import Frontier.Peel.Shortest

/-! Edges in G have not yet been separated. The only remaining
freedom is to choose a single assignment for the residual moduli n.
An obstruction is a minimal demand that cannot be met. -/
namespace Frontier.Conflict
open Finset Peel
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {n a b x y : I → ℕ}
variable {G H J C S T U : Edges I} {e : I × I} {i j : I} {d p : ℕ}

def outcome (n : I → ℕ) (G : Edges I) (a : I → ℕ) := G ∩ graph n a

def Possible (n : I → ℕ) (G : Edges I) := ∃ a : I → ℕ, ∀ e ∈ G, e ∉ graph n a

def Circuit (n : I → ℕ) (C : Edges I) :=
  ¬ Possible n C ∧ ∀ S ⊆ C, ¬ Possible n S → C ⊆ S

def core (n : I → ℕ) (G : Edges I) :=
  G.filter fun e => ∃ C ⊆ G, e ∈ C ∧ Circuit n C

def Better (n : I → ℕ) (G H : Edges I) :=
  ∀ a : I → ℕ, ∃ b, outcome n G b ⊆ outcome n H a

theorem mem_outcome : e ∈ outcome n G a ↔ e ∈ G ∧ e ∈ graph n a := mem_inter

theorem mem_core : e ∈ core n G ↔ ∃ C ⊆ G, e ∈ C ∧ Circuit n C := by
  refine ⟨fun h => (mem_filter.mp h).2,?_⟩
  rintro ⟨C,hC,he,hc⟩
  exact mem_filter.mpr ⟨hC he,C,hC,he,hc⟩

theorem within (n : I → ℕ) (G : Edges I) : core n G ⊆ G := filter_subset _ _

theorem mono (n : I → ℕ) (h : G ⊆ H) : core n G ⊆ core n H := by
  intro e he
  obtain ⟨C,hC,he,hc⟩ := mem_core.mp he
  exact mem_core.mpr ⟨C,hC.trans h,he,hc⟩

theorem inside (h : Circuit n C) (hc : C ⊆ G) : C ⊆ core n G :=
  fun _ he => mem_core.mpr ⟨C,hc,he,h⟩

theorem circuit (h : ¬Possible n G) : ∃ C ⊆ G, Circuit n C := by
  let V := G.powerset.filter fun S => ¬Possible n S
  have hh : G ∈ V := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h⟩
  obtain ⟨C,hc,hm⟩ := exists_min_image V Finset.card ⟨_,hh⟩
  obtain ⟨hu,hv⟩ := mem_filter.mp hc
  have ht := mem_powerset.mp hu
  refine ⟨C,ht,hv,?_⟩
  intro S hs hk
  have hsc := hm S (mem_filter.mpr ⟨mem_powerset.mpr (hs.trans ht),hk⟩)
  exact (eq_of_subset_of_card_le hs hsc).symm.subset

theorem possible_iff : Possible n G ↔ ∀ C ⊆ G, ¬Circuit n C := by
  refine ⟨?_,fun h => by
    by_contra hn
    obtain ⟨C,hC,hc⟩ := circuit hn
    exact h C hC hc⟩
  rintro ⟨a,ha⟩ C hC hc
  exact hc.1 ⟨a,fun e he => ha e (hC he)⟩

end
end Frontier.Conflict
