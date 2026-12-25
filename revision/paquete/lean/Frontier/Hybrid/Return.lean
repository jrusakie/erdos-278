import Frontier.Hybrid.Optimize
import Frontier.Hybrid.Lift

/-! Winning cell labels satisfy the uniform residue constraints.
Recover a single set of high labels, then reassemble each original class. -/
namespace Frontier.Hybrid
open Finset
variable {I : Type*} [LinearOrder I]
variable {n b c : I → ℕ} {d : ℕ} {t : Finset I} {x y : Fin d} {e : I × I}
variable {rows : List I} {a : I → ℕ}

def stack (n : I → ℕ) (t : Finset I) (d : ℕ) (b a : I → ℕ) :=
  let cache := Array.ofFn (layer n t d b a)
  fun x : ℕ => if hx : x < d then cache[x]'(by simpa only [cache,Array.size_ofFn] using hx)
    else (⟨0,a⟩ : Layered.Solution I)

theorem read_stack (n : I → ℕ) (t : Finset I) (b a : I → ℕ) (x : Fin d) :
    stack n t d b a x.val = layer n t d b a x := by simp [stack,x.isLt]

def localLabels (n : I → ℕ) (t : Finset I) (d : ℕ) (b a : I → ℕ) :=
  fun x => (stack n t d b a x).lab

theorem admissible (n : I → ℕ) (t : Finset I) (d : ℕ) (b a : I → ℕ)
    (i : I) (hi : i ∈ t) (x : ℕ) :
    localLabels n t d b a x i ≡ a i [MOD Glue.lock n t d i] := by
  by_cases hx : x < d
  · rw [localLabels,read_stack n t b a ⟨x,hx⟩]
    by_cases hw : Glue.lock n t d i = 1
    · rw [hw]; exact Nat.modEq_one
    · change stitch (anchors n t d) a _ i ≡ _ [MOD _]
      rw [stitch,ite_eq_left (show i ∈ anchors n t d from mem_filter.mpr ⟨hi,hw⟩)]
  · simp only [localLabels,stack,hx,dite_false]
    exact Nat.ModEq.refl _

theorem solvable (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n rows.toFinset) (b a : I → ℕ) :
    ∃ f, Difference.tabulated (Cut.positive hn d) d rows (slice n rows.toFinset d b)
      (localLabels n rows.toFinset d b a) = some f := by
  have ht : ∀ x < d, slice n rows.toFinset d b x ⊆ rows.toFinset := fun _ _ => filter_subset _ _
  have hs : Glue.Safe n rows.toFinset d (Glue.Same (Glue.lock n rows.toFinset d)) :=
    (Glue.least_lock hn (Nat.pos_of_dvd_of_pos hd (span_pos hn _))).mpr (fun _ _ => dvd_refl _)
  have he := hs (localLabels n rows.toFinset d b a)
    (fun i hi => ⟨a i,admissible n rows.toFinset d b a i hi⟩) b
  rw [Difference.tabulated_eq,← Option.isSome_iff_exists]
  exact (Difference.decide_iff (Cut.positive hn d) ht).mpr
    ((Glue.board_iff (Cut.positive hn d) ht).mp he)

def propose (hn : ∀ i, 0 < n i) (rows : List I) (d : ℕ) (b a : I → ℕ) : Entry I :=
  let t := rows.toFinset
  let cache := stack n t d b a
  let f := (Difference.tabulated (Cut.positive hn d) d rows (slice n t d b)
    (fun x => (cache x).lab)).getD (fun _ => 0)
  ⟨fun x => (cache x).cost,fun i => liftPair (spanOf n t) d (b i) (f (.inr i))⟩

theorem realize (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n rows.toFinset) (b a : I → ℕ) :
    let e := propose hn rows d b a
    e.vec = profile n rows.toFinset d e.lab := by
  obtain ⟨f,h⟩ := solvable hn hd b a
  have hh := h
  rw [Difference.tabulated_eq] at hh
  dsimp only [propose]
  unfold localLabels at h
  rw [h,Option.getD_some]
  simp only [lift_eq (span_pos hn _) hd]
  funext y
  by_cases hy : y < d
  · have he := Difference.realization hn hd b hh y hy
    refine Eq.trans ?_ he.symm
    rw [localLabels,read_stack n rows.toFinset b a ⟨y,hy⟩]
    exact exact_count hn _ _ _ _ _
  · rw [profile,project_out (Nat.pos_of_dvd_of_pos hd (span_pos hn _)) hy]
    simp [stack,hy]

end Frontier.Hybrid
