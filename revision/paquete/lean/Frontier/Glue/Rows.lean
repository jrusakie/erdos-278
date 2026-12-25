import Frontier.Glue.Move

/-! A right vertex is a row, not a modulus. Parallel copies are free
to make different choices. All cells carrying the same row must agree. -/
namespace Frontier.Glue
open Finset
open scoped Classical
noncomputable section

variable {V : Type*}

def board (r : V → ℕ) (d : ℕ) (U : ℕ → Finset V) (C : ℕ → V → ℕ) : Edges (ℕ ⊕ V) :=
  fun u v m c => ∃ x < d, ∃ i ∈ U x, u = .inl x ∧ v = .inr i ∧ m = r i ∧ c = C x i

def Coordinated (r : V → ℕ) (d : ℕ) (U : ℕ → Finset V) (C : ℕ → V → ℕ) :=
  ∃ (b : V → ℕ) (z : ℕ → ℕ), ∀ x < d, ∀ i ∈ U x, C x i + z x ≡ b i [MOD r i]

variable {r n : V → ℕ} {t : Finset V} {d : ℕ} {U : ℕ → Finset V} {C : ℕ → V → ℕ}

theorem board_iff (hr : ∀ i, 0 < r i) (ht : ∀ x < d, U x ⊆ t) :
    Coordinated r d U C ↔ Balanced (board r d U C) := by
  have hb : Bounds (board r d U C) (spanOf r t) := by
    rintro _ _ _ _ ⟨x,hx,i,hi,rfl,rfl,rfl,rfl⟩
    exact ⟨hr i,Nat.le_of_dvd (span_pos hr _) (dvd_lcm (ht x hx hi))⟩
  let s := (range d).disjSum t
  have hs : ∀ u v m a, board r d U C u v m a → u ∈ s ∧ v ∈ s := by
    rintro _ _ _ _ ⟨x,hx,i,hi,rfl,rfl,rfl,rfl⟩
    exact ⟨mem_disjSum.mpr (.inl ⟨x,mem_range.mpr hx,rfl⟩),
      mem_disjSum.mpr (.inr ⟨i,ht x hx hi,rfl⟩)⟩
  rw [← solvable hb s hs]
  constructor
  · rintro ⟨b,z,h⟩
    refine ⟨Sum.elim z b,?_⟩
    rintro _ _ _ _ ⟨x,hx,i,hi,rfl,rfl,rfl,rfl⟩
    simpa only [Sum.elim_inl,Sum.elim_inr,add_comm] using h x hx i hi
  · rintro ⟨f,h⟩
    refine ⟨fun i => f (.inr i),fun x => f (.inl x),?_⟩
    intro x hx i hi
    rw [add_comm]
    exact h _ _ _ _ ⟨x,hx,i,hi,rfl,rfl,rfl,rfl⟩

theorem single_source (hr : ∀ i, 0 < r i) (ht : ∀ x < d, U x ⊆ t)
    (h : Balanced (board r d U C)) :
    ∃ b, ∀ x < d, Cut.gap r t (U x) b = Cut.gap r t (U x) (C x) := by
  obtain ⟨b,z,hz⟩ := (board_iff hr ht).mpr h
  exact ⟨b,fun x hx => (shift hr (ht x hx) (hz x hx)).symm⟩

theorem constant (hr : ∀ i, 0 < r i) (ht : ∀ x < d, U x ⊆ t) (b : V → ℕ) :
    Balanced (board r d U fun _ => b) :=
  (board_iff hr ht).mp ⟨b,fun _ => 0,fun _ _ _ _ => by simp [Nat.ModEq.refl]⟩

end
end Frontier.Glue
