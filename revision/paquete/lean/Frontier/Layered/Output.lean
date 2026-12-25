import Frontier.Layered.Stack

/-! Reconstruction by the certified difference solver. The fallback in
getD is unreachable under the divisor hypothesis. -/
namespace Frontier.Layered
open Finset
variable {I : Type*} [DecidableEq I]
variable {n w a b c : I → ℕ} {d : ℕ} {rows : List I}

def propose (hn : ∀ i, 0 < n i) (rows : List I) (d : ℕ) (b a : I → ℕ) : Entry I :=
  let cache := stack n rows d b a
  let f := (Difference.tabulated (Cut.positive hn d) d rows (slice n rows.toFinset d b)
    (fun x => (cache x).lab)).getD (fun _ => 0)
  ⟨fun x => (cache x).cost,Cut.labels n rows.toFinset d b (fun i => f (.inr i))⟩

theorem realize (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n rows.toFinset) (b a : I → ℕ) :
    let e := propose hn rows d b a
    e.vec = profile n rows.toFinset d e.lab := by
  obtain ⟨f,h⟩ := solvable hn hd b a
  have hh := h
  rw [Difference.tabulated_eq] at hh
  dsimp only [propose]
  unfold localLabels at h
  rw [h,Option.getD_some]
  funext x
  by_cases hx : x < d
  · exact (local_best hn rows b a hx).1.trans (Difference.realization hn hd b hh x hx).symm
  · rw [profile,project_out (Nat.pos_of_dvd_of_pos hd (span_pos hn _)) hx]
    simp [stack,hx]

theorem compare_labels (hn : ∀ i, 0 < n i) (h : ∀ i ∈ rows.toFinset,
    c i ≡ a i [MOD Glue.lock n rows.toFinset d i]) (b : I → ℕ) {x : ℕ} (hx : x < d) :
    (propose hn rows d b a).vec x ≤
      Cut.gap (rest n d) rows.toFinset (slice n rows.toFinset d b x) c := by
  let u := stitch rows.toFinset c a
  have hu : Admits (Glue.lock n rows.toFinset d) a u := by
    intro i
    unfold u stitch
    split
    · next hi => exact h i hi
    · exact Nat.ModEq.refl _
  apply ((local_best hn rows b a hx).2 u hu).trans_eq
  have he : avoids (rest n d) (slice n rows.toFinset d b x) u =
      avoids (rest n d) (slice n rows.toFinset d b x) c := by
    funext y
    apply propext
    unfold avoids
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    rw [show u i = c i from ite_eq_left (mem_filter.mp hi).1]
  unfold Cut.gap
  congr 2

end Frontier.Layered
