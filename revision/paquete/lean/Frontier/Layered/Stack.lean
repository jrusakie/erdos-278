import Frontier.Layered.Cell

/-! Each cell is solved independently at the fixed anchor. -/
namespace Frontier.Layered
open Finset
variable {I : Type*} [DecidableEq I]
variable {n w a b c : I → ℕ} {d : ℕ} {rows : List I}

def layer (n : I → ℕ) (rows : List I) (d : ℕ) (b a : I → ℕ) (x : ℕ) :=
  cell (rest n d) (Glue.lock n rows.toFinset d) a rows (slice n rows.toFinset d b x)

def stack (n : I → ℕ) (rows : List I) (d : ℕ) (b a : I → ℕ) :=
  let cache := Array.ofFn (fun x : Fin d => layer n rows d b a x.val)
  fun x : ℕ => if hx : x < d then cache[x]'(by simpa only [cache,Array.size_ofFn] using hx)
    else (⟨0,a⟩ : Solution I)

def localLabels (n : I → ℕ) (rows : List I) (d : ℕ) (b a : I → ℕ) :=
  fun x => (stack n rows d b a x).lab

theorem read_stack (n : I → ℕ) (rows : List I) (b a : I → ℕ) {x : ℕ} (hx : x < d) :
    stack n rows d b a x = layer n rows d b a x := by simp [stack,hx]

theorem fixed (hn : ∀ i, 0 < n i) (rows : List I) (d : ℕ) (b a : I → ℕ) (x : ℕ) :
    Admits (Glue.lock n rows.toFinset d) a (localLabels n rows d b a x) := by
  by_cases hx : x < d
  · rw [localLabels,read_stack n rows b a hx]
    exact (cell_best (Cut.positive hn d) (Glue.lock n rows.toFinset d) a
      (show slice n rows.toFinset d b x ⊆ rows.toFinset from filter_subset _ _)).1
  · rw [localLabels,stack]
    simp only [hx,dite_false]
    exact fun _ => Nat.ModEq.refl _

theorem local_best (hn : ∀ i, 0 < n i) (rows : List I) (b a : I → ℕ) {x : ℕ} (hx : x < d) :
    let G := Cut.gap (rest n d) rows.toFinset (slice n rows.toFinset d b x)
    let k := (stack n rows d b a x).cost
    k = G (localLabels n rows d b a x) ∧
    ∀ c, Admits (Glue.lock n rows.toFinset d) a c → k ≤ G c := by
  dsimp only [localLabels]
  rw [read_stack n rows b a hx]
  exact (cell_best (Cut.positive hn d) (Glue.lock n rows.toFinset d) a
    (show slice n rows.toFinset d b x ⊆ rows.toFinset from filter_subset _ _)).2

theorem solvable (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n rows.toFinset) (b a : I → ℕ) :
    ∃ f, Difference.tabulated (Cut.positive hn d) d rows (slice n rows.toFinset d b)
      (localLabels n rows d b a) = some f := by
  have hp := Nat.pos_of_dvd_of_pos hd (span_pos hn _)
  have ht : ∀ x < d, slice n rows.toFinset d b x ⊆ rows.toFinset := fun _ _ => filter_subset _ _
  have hs : Glue.Safe n rows.toFinset d (Glue.Same (Glue.lock n rows.toFinset d)) :=
    (Glue.least_lock hn hp).mpr (fun _ _ => dvd_refl _)
  have he := hs (localLabels n rows d b a) (fun i _ => ⟨a i,fun x => fixed hn rows d b a x i⟩) b
  rw [Difference.tabulated_eq,← Option.isSome_iff_exists]
  exact (Difference.decide_iff (Cut.positive hn d) ht).mpr
    ((Glue.board_iff (Cut.positive hn d) ht).mp he)


end Frontier.Layered
