import Frontier.Difference.Matrix

/-! Executable test, agreement with the walk condition, recovery of
one label per row, preservation of every selected local count. -/
namespace Frontier.Difference
open Glue
variable {V : Type*}
variable [DecidableEq V] {r n : V → ℕ} {d : ℕ} {rows : List V}
    {U : ℕ → Finset V} {C : ℕ → V → ℕ}

def test (hr : ∀ i, 0 < r i) (d : ℕ) (rows : List V)
    (U : ℕ → Finset V) (C : ℕ → V → ℕ) : Option (ℕ ⊕ V → ℕ) :=
  solve (vertices d rows) (matrix hr U C)

theorem certified (hr : ∀ i, 0 < r i) (ht : ∀ x < d, U x ⊆ rows.toFinset)
    {f : ℕ ⊕ V → ℕ} (h : test hr d rows U C = some f) :
    Fits (board r d U C) f := by
  have hh := correct (show (vertices d rows).Nodup from List.nodup_dedup _) (mirror hr U C)
  unfold test at h
  rw [h] at hh
  exact (verified hr ht f).mp hh

theorem decide_iff (hr : ∀ i, 0 < r i) (ht : ∀ x < d, U x ⊆ rows.toFinset) :
    (test hr d rows U C).isSome = true ↔ Balanced (board r d U C) := by
  rw [test,success (show (vertices d rows).Nodup from List.nodup_dedup _) (mirror hr U C),
    ← board_iff hr ht]
  constructor
  · rintro ⟨f,hf⟩
    have hh := (verified hr ht f).mp (show Subsystem (matrix hr U C) (vertices d rows) f from hf)
    refine ⟨fun i => f (.inr i),fun x => f (.inl x),?_⟩
    intro x hx i hi
    rw [add_comm]
    exact hh _ _ _ _ ⟨x,hx,i,hi,rfl,rfl,rfl,rfl⟩
  · rintro ⟨b,z,h⟩
    refine ⟨Sum.elim z b,(verified hr ht _).mpr ?_⟩
    rintro _ _ _ _ ⟨x,hx,i,hi,rfl,rfl,rfl,rfl⟩
    simpa only [Sum.elim_inl,Sum.elim_inr,add_comm] using h x hx i hi

theorem counts (hr : ∀ i, 0 < r i) (ht : ∀ x < d, U x ⊆ rows.toFinset)
    {f : ℕ ⊕ V → ℕ} (h : test hr d rows U C = some f) (x : ℕ) (hx : x < d) :
    Cut.gap r rows.toFinset (U x) (fun i => f (.inr i)) = Cut.gap r rows.toFinset (U x) (C x) := by
  symm
  apply shift hr (ht x hx) (x := f (.inl x))
  intro i hi
  rw [add_comm]
  exact certified hr ht h _ _ _ _ ⟨x,hx,i,hi,rfl,rfl,rfl,rfl⟩

theorem realization (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n rows.toFinset) (b : V → ℕ)
    {f : ℕ ⊕ V → ℕ} (h : test (Cut.positive hn d) d rows (slice n rows.toFinset d b) C = some f) :
    ∀ x < d, profile n rows.toFinset d
      (Cut.labels n rows.toFinset d b (fun i => f (.inr i))) x =
      Cut.gap (rest n d) rows.toFinset (slice n rows.toFinset d b x) (C x) := by
  intro x hx
  rw [Cut.cell hn hd _ _ hx]
  exact counts _ (fun _ _ => Finset.filter_subset _ _) h _ hx

end Frontier.Difference
