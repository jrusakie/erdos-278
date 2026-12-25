import Frontier.Cut.Probe

/-! Even a positively deficient one-row continuation can require
discarding *every* optimal placement of the prefix. -/
namespace Frontier.Cut.Small
open Finset

def rows := ({6,10} : Finset ℕ)
def plan : Plan ℕ := .fork (.one 6) (.one 10)
def add (i : ℕ) := Plan.fork plan (.one i)
def n (i : ℕ) := max i 1

theorem hn (i : ℕ) : 0 < n i := by unfold n; omega

theorem base : MinimumHoles n rows 22 := by
  have hh := from_plan hn (T := plan) (by simp [plan,Plan.Valid,Plan.rows])
  rwa [show plan.rows = rows by decide +kernel,show holes n plan = 22 by decide +kernel] at hh

theorem measured : Defect n rows 2 22 10 := by
  obtain ⟨K,hk⟩ := exists_defect (by decide : 0 < 2) base
  have h := (calibrate hn (by decide +kernel) base hk
    (i := 62) (by decide +kernel) (by decide +kernel)).2.2
  have he := h.computed hn (T := add 62)
    (by simp [add,plan,Plan.Valid,Plan.rows]) (by decide +kernel)
  rw [show holes n (add 62) = 670 by decide +kernel,show spanOf n rows = 30 by decide +kernel] at he
  rwa [show K = 10 by omega] at hk

theorem all_lost :
    MinimumHoles n (rows ∪ {4}) 31 ∧
    ∀ a, (clear n rows a).card = 22 → ∀ b,
      32 ≤ (clear n (rows ∪ {4}) (stitch rows a b)).card := by
  constructor
  · have hh := from_plan hn (T := add 4) (by simp [add,plan,Plan.Valid,Plan.rows])
    rwa [show (add 4).rows = rows ∪ {4} by decide +kernel,
      show holes n (add 4) = 31 by decide +kernel] at hh
  intro a ha b
  have hm := singleton_min (positive hn 2) 4
  rw [show rest n 2 4 - 1 = 1 by decide +kernel] at hm
  obtain ⟨z,hz,hb⟩ := surcharge hn (s := rows) (by decide +kernel) (by decide +kernel)
    hm (by decide) a b
  have := measured.1 _ ha _ hz
  omega

end Frontier.Cut.Small
