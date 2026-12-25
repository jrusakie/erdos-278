import Frontier.Layered.Tree

/-! Scale an optimum in the active period up to the shared period. -/
namespace Frontier.Layered
open Finset
variable {I : Type*} [DecidableEq I]
variable {n w a c : I → ℕ} {d : ℕ} {s t : Finset I}

omit [DecidableEq I] in
theorem stretch (hn : ∀ i, 0 < n i) (hs : s ⊆ t) (c : I → ℕ) :
    Cut.gap n t s c = spanOf n t / spanOf n s * (clear n s c).card := by
  classical
  have hh : spanOf n s ∣ spanOf n t := Finset.lcm_dvd fun _ hi => dvd_lcm (hs hi)
  have he : Points.expand (clear n s c) (spanOf n s) (spanOf n t) =
      (range (spanOf n t)).filter (avoids n s c) := by
    ext x
    simp only [Points.expand,mem_filter,mem_clear,Nat.mod_lt _ (span_pos hn s),true_and,avoid_reduced]
  rw [Cut.gap,← he]
  exact Points.expand_card (S := clear n s c) (filter_subset _ _) hh

def subplan (rows : List I) (s : Finset I) : Plan I :=
  Plan.ofList (rows.filter (fun i => i ∈ s)).dedup

theorem subplan_rows {rows : List I} (hs : s ⊆ rows.toFinset) :
    (subplan rows s).rows = s := by
  rw [subplan,Plan.ofList_rows]
  ext i
  simp only [List.mem_toFinset,List.mem_dedup,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (hs h),h⟩⟩

structure Solution (I : Type*) where
  cost : ℕ
  lab : I → ℕ

def cell (n w a : I → ℕ) (rows : List I) (s : Finset I) : Solution I :=
  let x := best n w a (subplan rows s)
  ⟨spanOf n rows.toFinset / spanOf n s * x.vec 0, x.lab⟩

theorem cell_best (hn : ∀ i, 0 < n i) (w a : I → ℕ) {rows : List I} (hs : s ⊆ rows.toFinset) :
    let x := cell n w a rows s
    Admits w a x.lab ∧ x.cost = Cut.gap n rows.toFinset s x.lab ∧
    ∀ c, Admits w a c → x.cost ≤ Cut.gap n rows.toFinset s c := by
  have h := optimal hn w a (subplan rows s) (Plan.ofList_valid _ (List.nodup_dedup _))
  dsimp only [cell] at h ⊢
  rw [subplan_rows hs] at h
  refine ⟨h.1,by rw [stretch hn hs,h.2.1],fun c hc => ?_⟩
  rw [stretch hn hs]
  exact Nat.mul_le_mul_left _ (h.2.2 c hc)

end Frontier.Layered
