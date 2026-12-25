import Frontier.Paths.Order

/-! Conditional minimization and maximization are different.
Unweighted sums of two-row union densities expose both orders. -/
namespace Frontier.Paths
open Finset Peel Conflict
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c x y : I → ℕ} {S T U V W : Finset I}
variable {E F H K : Edges I} {i j k u v : I} {d e f : ℕ}
variable [Fintype I]

def pairSum (n x : I → ℕ) (F : Edges I) :=
  ∑ e ∈ F, fraction n x {e.1,e.2}

def Lower (n : I → ℕ) (E : Edges I) (S : Finset I) (a b : I → ℕ) :=
  ∀ F ⊆ E, ∀ x, Fixed S a x → ∃ y, Fixed S b y ∧ pairSum n y F ≤ pairSum n x F

def Higher (n : I → ℕ) (E : Edges I) (S : Finset I) (a b : I → ℕ) :=
  ∀ F ⊆ E, ∀ x, Fixed S a x → ∃ y, Fixed S b y ∧ pairSum n x F ≤ pairSum n y F

theorem pair_le (hn : ∀ i, 0 < n i) {e : I × I} :
    fraction n b {e.1,e.2} ≤ fraction n a {e.1,e.2} ↔ (e ∈ graph n a → e ∈ graph n b) := by
  obtain ⟨i,j⟩ := e
  change fraction n b {i,j} ≤ fraction n a {i,j} ↔ _
  rw [mem_graph,mem_graph]
  constructor
  · intro h ha
    by_contra hb
    exact (separate_best hn hb a).2.mp h ha
  intro h
  have he : Compact.Nested n {i,j} a b := by
    intro x hx y hy hh
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact Nat.ModEq.refl _
    · exact h hh
    · rw [Nat.gcd_comm] at hh ⊢
      exact (h hh.symm).symm
    exact Nat.ModEq.refl _
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Compact.transfer hn he)) (Nat.cast_nonneg _)

theorem subset_pay (hn : ∀ i, 0 < n i) (h : outcome n E x ⊆ outcome n E y) (hf : F ⊆ E) :
    pairSum n y F ≤ pairSum n x F :=
  sum_le_sum fun _ he => (pair_le hn).mpr fun hh =>
    (mem_outcome.mp (h (mem_outcome.mpr ⟨hf he,hh⟩))).2

theorem penalize (hn : ∀ i, 0 < n i) {e : I × I} (he : e ∈ F)
    (hx : e ∈ graph n x) (hy : e ∉ graph n y) (h : F ⊆ graph n x) :
    pairSum n x F < pairSum n y F := by
  refine sum_lt_sum ?_ ⟨e,he,lt_of_not_ge (fun hh => hy ((pair_le hn).mp hh hx))⟩
  exact fun _ hh => (pair_le hn).mpr fun _ => h hh

theorem reward (hn : ∀ i, 0 < n i) {e : I × I} (he : e ∈ F)
    (hx : e ∉ graph n x) (hy : e ∈ graph n y) (h : ∀ f ∈ F, f ∉ graph n x) :
    pairSum n y F < pairSum n x F := by
  refine sum_lt_sum ?_ ⟨e,he,lt_of_not_ge (fun hh => hx ((pair_le hn).mp hh hy))⟩
  exact fun f hh => (pair_le hn).mpr fun hu => (h f hh hu).elim

end
end Frontier.Paths
