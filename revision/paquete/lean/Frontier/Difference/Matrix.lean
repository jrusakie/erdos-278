import Frontier.Glue.Criteria
import Frontier.Difference.Solver

/-! A difference matrix for the bipartite graph of active cells and
individual rows. -/
namespace Frontier.Difference
open Glue
variable {V : Type*}
variable [DecidableEq V] {r : V → ℕ} {d : ℕ} {t : Finset V}
    {U : ℕ → Finset V} {C : ℕ → V → ℕ}

def arc (hr : ∀ i, 0 < r i) (U : ℕ → Finset V) (C : ℕ → V → ℕ) (x : ℕ) (i : V) : Rule :=
  if i ∈ U x then some ⟨r i,C x i,hr i⟩ else whole

def matrix (hr : ∀ i, 0 < r i) (U : ℕ → Finset V) (C : ℕ → V → ℕ) : System (ℕ ⊕ V)
  | .inl x,.inr i => arc hr U C x i
  | .inr i,.inl x => flip (arc hr U C x i)
  | _,_ => whole

theorem mirror (hr : ∀ i, 0 < r i) (U : ℕ → Finset V) (C : ℕ → V → ℕ) :
    Mirrors (matrix hr U C) := by
  intro i j x y
  cases i <;> cases j <;> simp only [matrix,turn,any]

def vertices (d : ℕ) (rows : List V) : List (ℕ ⊕ V) :=
  ((List.range d).map Sum.inl ++ rows.map Sum.inr).dedup

theorem inside_left (x : ℕ) (d : ℕ) (rows : List V) :
    Sum.inl x ∈ vertices d rows ↔ x < d := by simp [vertices]

theorem inside_right (i : V) (d : ℕ) (rows : List V) :
    Sum.inr i ∈ vertices d rows ↔ i ∈ rows.toFinset := by simp [vertices]

theorem verified (hr : ∀ i, 0 < r i) {rows : List V} (ht : ∀ x < d, U x ⊆ rows.toFinset)
    (f : ℕ ⊕ V → ℕ) :
    Subsystem (matrix hr U C) (vertices d rows) f ↔ Fits (board r d U C) f := by
  constructor
  · intro h
    rintro _ _ _ _ ⟨x,hx,i,hi,rfl,rfl,rfl,rfl⟩
    have hh := h _ ((inside_left _ _ _).mpr hx) _ ((inside_right _ _ _).mpr (ht x hx hi))
    rwa [matrix,arc,ite_eq_left hi] at hh
  · intro hf
    have hh (x : ℕ) (hx : Sum.inl x ∈ vertices d rows) (i : V) :
        Allows (arc hr U C x i) (f (.inl x)) (f (.inr i)) := by
      by_cases hi : i ∈ U x
      · rw [arc,ite_eq_left hi]
        exact hf _ _ _ _ ⟨x,(inside_left _ _ _).mp hx,i,hi,rfl,rfl,rfl,rfl⟩
      · rw [arc,ite_eq_right hi]
        exact any _ _
    intro i hi j hj
    cases i <;> cases j <;> simp only [matrix,any,turn]
    · exact hh _ hi _
    · exact hh _ hj _

end Frontier.Difference
