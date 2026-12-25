import Frontier.Paths.Attach

/-! Exact positive feasibility, without choosing a separate value
of any shared coordinate for different demands. -/
namespace Frontier.Paths
open Finset Peel Conflict
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c x y : I → ℕ} {S T U V W : Finset I}
variable {E F H K : Edges I} {i j k u v : I} {d e f : ℕ}
variable [Fintype I]

theorem Coherent.finish (hn : ∀ i, 0 < n i) (h : Coherent n E S U a)
    (hu : Disjoint S U) (hv : S ∪ U = univ) :
    ∃ x, Fixed S a x ∧ E ⊆ graph n x := by
  induction U using Finset.induction_on generalizing S a with
  | empty =>
    rw [union_empty] at hv
    subst S
    refine ⟨a,fun _ _ => rfl,?_⟩
    rintro ⟨i,j⟩ he
    exact (mem_graph _ _ _ _).mpr (h _ (mem_univ i) _ (mem_univ j) _
      (Arc.link (Or.inl he) (dvd_refl _)))
  | @insert u U hx ih =>
    obtain ⟨hs,hd⟩ := disjoint_insert_right.mp hu
    obtain ⟨b,hb,hc⟩ := h.insert hn hs
    rw [union_insert] at hv
    obtain ⟨x,hh,he⟩ := ih hc (disjoint_insert_left.mpr ⟨hx,hd⟩)
      (by rw [insert_union,hv])
    exact ⟨x,fun i hi => (hh _ (mem_insert_of_mem hi)).trans (hb i hi),he⟩

theorem Arc.forced (ha : Arc E i j) (he : E ⊆ graph n x) :
    x i ≡ x j [MOD Sieve.edge n i j] := by
  rcases ha with hh|hh
  · exact (mem_graph _ _ _ _).mp (he hh)
  rw [Sieve.edge,Nat.gcd_comm]
  exact ((mem_graph _ _ _ _).mp (he hh)).symm

theorem Segment.forced (hp : Segment n E i j T d) (he : E ⊆ graph n x) :
    x i ≡ x j [MOD d] := by
  induction hp with
  | one ha _ => exact ha.forced he
  | cons ha _ _ _ _ ih =>
    exact ((ha.forced he).of_dvd (Nat.gcd_dvd_left _ _)).trans (ih.of_dvd (Nat.gcd_dvd_right _ _))

def Pass (n : I → ℕ) (E : Edges I) (S : Finset I) (a : I → ℕ) :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ T ⊆ Sᶜ, ∀ d, Segment n E i j T d → a i ≡ a j [MOD d]

theorem possible (hn : ∀ i, 0 < n i) :
    (∃ x, Fixed S a x ∧ E ⊆ graph n x) ↔ Pass n E S a := by
  constructor
  · rintro ⟨x,hx,he⟩ i hi j hj T _ d hp
    rw [← hx _ hi,← hx _ hj]
    exact hp.forced he
  intro h
  have hh : Coherent n E S Sᶜ a := by
    intro i hi j hj d hd
    rcases hd with rfl|⟨T,ht,e,hp,he⟩
    · exact Nat.ModEq.refl _
    exact (h i hi j hj T ht e hp).of_dvd he
  exact hh.finish hn disjoint_compl_right (by simp)

end
end Frontier.Paths
