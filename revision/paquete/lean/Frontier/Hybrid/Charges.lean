import Frontier.Hybrid.Copies

/-! Each queried scope pays for the shared edges and only its own
additional interactions. -/
namespace Frontier.Hybrid
open Finset
variable {I : Type*} [LinearOrder I]
variable {n b c : I → ℕ} {d : ℕ} {t : Finset I} {x y : Fin d} {e : I × I}

theorem incident_bound (hn : ∀ i, 0 < n i) {S : Finset (Node I d)} {Q : Finset (I × I)}
    (h : ∀ y : Fin d, ∀ e ∈ edges n t d b y,
      vertex (anchors n t d) y e.1 ∈ S ∨ vertex (anchors n t d) y e.2 ∈ S → e ∈ Q) :
    (Compact.incident (graph n t d b) S).card ≤ Q.card := by
  let D := Compact.incident (graph n t d b) S
  have hi : Set.InjOn (forget (I := I) (d := d)) (D : Set (Link I d)) :=
    (projection (t := t) (b := b) (d := d) hn).mono (fun _ hf => (Compact.in_incident.mp hf).1)
  apply (card_image_of_injOn hi).ge.trans
  apply card_le_card
  intro u hu
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hu
  obtain ⟨hg,hs⟩ := Compact.in_incident.mp hf
  obtain ⟨y,e,he,rfl⟩ := in_graph.mp hg
  exact h y e he hs

theorem shared_bound (hn : ∀ i, 0 < n i) (t : Finset I) (d : ℕ) (b : I → ℕ) :
    (Compact.incident (graph n t d b) (commonVars (anchors n t d) d)).card ≤
      (shared n t d b).card := by
  apply incident_bound hn
  intro y e he hh
  have hm (i) (hi : vertex (anchors n t d) y i ∈ commonVars (anchors n t d) d) :
      i ∈ anchors n t d := by
    obtain ⟨j,hj,h⟩ := mem_image.mp hi
    exact (show j = i from congrArg Prod.fst h) ▸ hj
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨y,mem_univ _,he⟩,hh.imp (hm _) (hm _)⟩

theorem scope_bound (hn : ∀ i, 0 < n i) (t : Finset I) (b : I → ℕ) (x : Fin d) :
    (Compact.incident (graph n t d b) (scope n t d b x)).card ≤
      (shared n t d b).card + (privateEdges n t d b x).card := by
  rw [← card_union_of_disjoint (shared_disjoint n t d b x)]
  apply incident_bound hn
  intro y e he hh
  by_cases h : y = x
  · subst y
    exact mem_union.mpr (local_or_shared he)
  · apply mem_union_left
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨y,mem_univ _,he⟩,
      hh.imp (fun hl => (belongs hl).resolve_right h) (fun hr => (belongs hr).resolve_right h)⟩

def weight (s : Finset I) (f : I → ℕ) := ∏ i ∈ s, (f i+1)

theorem left_prod (J : Finset I) (z : Node I d → ℕ) :
    (∏ v ∈ commonVars J d, (z v+1)) = weight J (fun i => z (i,none)) := by
  rw [commonVars,prod_image]
  · rfl
  · exact fun _ _ _ _ h => congrArg Prod.fst h

theorem right_prod (U J : Finset I) (x : Fin d) (z : Node I d → ℕ) :
    (∏ v ∈ localVars U J x, (z v+1)) = weight (U \ J) (fun i => z (i,some x)) := by
  rw [localVars,prod_image]
  · rfl
  · exact fun _ _ _ _ h => congrArg Prod.fst h

theorem products (hn : ∀ i, 0 < n i) {z : Node I d → ℕ} (h : Compact.Cheap (graph n t d b) z) :
    let L := weight (anchors n t d) (fun i => z (i,none))
    L ≤ 2^(shared n t d b).card ∧
    ∀ x : Fin d, L * weight (users n t d b x \ anchors n t d) (fun i => z (i,some x)) ≤
      2^((shared n t d b).card + (privateEdges n t d b x).card) := by
  dsimp only
  constructor
  · rw [← left_prod]
    exact (h _).trans (Nat.pow_le_pow_right (by decide) (shared_bound hn _ _ _))
  · intro x
    have hh := (h _).trans (Nat.pow_le_pow_right (by decide) (scope_bound hn t b x))
    rwa [scope,prod_union (disjoint _ _ _),left_prod,right_prod] at hh

end Frontier.Hybrid
