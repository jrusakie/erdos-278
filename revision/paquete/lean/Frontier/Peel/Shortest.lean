import Frontier.Peel.Graphs

/-! Exact minimum length, with representatives, even for the
problem restricted to unweighted sums of two-row coverages. -/
namespace Frontier.Peel
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I]

def lookup (n : I → ℕ) (g : Edges I) :=
  ((trials n).filter (fun a => decide (graph n a = g))).headD (fun _ => 0)

def menu (n : I → ℕ) := (basis n).toList.map (lookup n)

variable {n : I → ℕ} {C : List (I → ℕ)} {g : Edges I}

theorem lookup_spec (hg : g ∈ basis n) :
    lookup n g ∈ trials n ∧ graph n (lookup n g) = g := by
  obtain ⟨a,ha,he⟩ := mem_image.mp (mem_filter.mp hg).1
  let f := fun a => decide (graph n a = g)
  have hh : a ∈ (trials n).filter f :=
    List.mem_filter.mpr ⟨List.mem_toFinset.mp ha,decide_eq_true he⟩
  have hm : lookup n g ∈ (trials n).filter f := by
    change ((trials n).filter f).headD _ ∈ _
    cases hc : (trials n).filter f with
    | nil => rw [hc] at hh; exact (List.not_mem_nil hh).elim
    | cons => simp
  have ht := List.mem_filter.mp hm
  exact ⟨ht.1,of_decide_eq_true ht.2⟩

theorem once (n : I → ℕ) : (menu n).map (graph n) = (basis n).toList := by
  rw [menu,List.map_map]
  refine Eq.trans (b := (basis n).toList.map id) (List.map_congr_left ?_) (List.map_id _)
  intro g hg
  exact (lookup_spec (mem_toList.mp hg)).2

theorem suffices_all (hn : ∀ i, 0 < n i) : Universal n (menu n) := by
  apply implements hn
  apply (represented hn _).mpr
  intro g hg
  exact mem_image.mpr ⟨lookup n g,List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨g,mem_toList.mpr hg,rfl⟩),(lookup_spec hg).2⟩

theorem minimum_size (n : I → ℕ) : (menu n).length = (basis n).card := by
  rw [menu,List.length_map,length_toList]

theorem lower (hn : ∀ i, 0 < n i) (h : Pairwise n C) : (basis n).card ≤ C.length :=
  (card_le_card ((represented hn _).mp (necessary hn h))).trans
    (card_image_le.trans (List.toFinset_card_le _))

theorem shortest (hn : ∀ i, 0 < n i) :
    Universal n (menu n) ∧
    (∀ C, Pairwise n C → (menu n).length ≤ C.length) ∧
    (menu n).length ≤ (trials n).length ∧ (trials n).length ≤ 2^capBits (Fintype.card I) := by
  rw [minimum_size]
  exact ⟨suffices_all hn,fun _ => lower hn,lower hn (pairs (trials_universal hn)),
    trials_bound _⟩

end
end Frontier.Peel
