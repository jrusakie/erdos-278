import Frontier.Sieve.Bound

/-! Arithmetic preprocessing, common to every objective. Even a
nonoptimal choice on the retained edges can be lifted exactly. -/
namespace Frontier.Sieve
open Finset Peel
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {n a b : I → ℕ} {G H : Edges I}
variable {i j u v : I} {d p k r s w h : ℕ} {x : I × ℕ}
open Conflict

def result (n : I → ℕ) :=
  run n (moves I (Fintype.card I) (height n)) (univ : Finset I).offDiag.card univ.offDiag

def net (n : I → ℕ) := (result n).1

def lift (n a : I → ℕ) (i : I) := (result n).2 a i % n i

theorem final_state (hn : ∀ i, 0 < n i) :
    Ended n (moves I (Fintype.card I) (height n)) univ.offDiag (result n) := by
  refine finished hn _ ?_ le_rfl
  intro i j he
  have hh := (mem_offDiag.mp he).2.2
  exact ⟨hh,mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hh.symm⟩⟩

theorem stable (hn : ∀ i, 0 < n i) :
    Simple (net n) ∧ Stable n (moves I (Fintype.card I) (height n)) (net n) ∧
    ∀ G ⊆ (univ : Finset I).offDiag, Stable n (moves I (Fintype.card I) (height n)) G →
      G ⊆ net n := by
  obtain ⟨_,hs,ht,hg,_⟩ := final_state hn
  exact ⟨hs,ht,hg⟩

theorem common (hn : ∀ i, 0 < n i) (hw : Thin (net n) w) (he : (i,j) ∈ net n) :
    edge n i j ∣ ceiling (Fintype.card I) w :=
  bounded hn le_rfl (stable hn).2.1 (stable hn).1 hw he

theorem small_lift (hn : ∀ i, 0 < n i) (a : I → ℕ) (i : I) : lift n a i < n i :=
  Nat.mod_lt _ (hn _)

theorem exact_lift (hn : ∀ i, 0 < n i) (a : I → ℕ) :
    outcome n univ.offDiag (lift n a) = outcome n (net n) a := by
  have hh := (final_state hn).2.2.2.2 a
  rw [← show outcome n univ.offDiag ((result n).2 a) = outcome n (net n) a from hh]
  exact congrArg (fun Z => univ.offDiag ∩ Z)
    (same (fun i => Nat.mod_modEq ((result n).2 a i) (n i)))

theorem improves (hn : ∀ i, 0 < n i) (a : I → ℕ) :
    Compact.Nested n univ (lift n a) a := by
  rw [nested,exact_lift hn]
  exact inter_subset_inter (final_state hn).1 Subset.rfl

theorem contains_core (hn : ∀ i, 0 < n i) :
    core n univ.offDiag ⊆ net n :=
  order.mp (fun a => ⟨lift n a,(exact_lift hn a).subset⟩)

end
end Frontier.Sieve
