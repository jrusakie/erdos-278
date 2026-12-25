import Frontier.Examples.Certified
import Frontier.Chain

/-! The three-row example on the first page. Compute the complete
small tree in the kernel and check a specific attaining placement. -/
namespace Frontier.First
open Finset Points Parity CongruenceCovering Erdos278

def S : Cells := {2,6,10}
def tree : Plan ℕ := .fork (.one 2) (.fork (.one 6) (.one 10))
def n (i : ℕ) := max i 1
def marks (i : ℕ) := if i=2 then 0 else 1
def missed (a : ℕ → ℕ) := remove (remove (remove (range 30) 2 (a 2)) 6 (a 6)) 10 (a 10)

theorem exact_tree : holes n tree = 8 := by decide +kernel

theorem mem (a : ℕ → ℕ) (x : ℕ) :
    x ∈ missed a ↔ x < 30 ∧ avoids id S a x := by
  simp [missed,remove,avoids,S,and_assoc,and_comm,and_left_comm]

theorem bound (a : ℕ → ℕ) : 8 ≤ (missed a).card := by
  have he : missed a = clear n tree.rows a := by
    ext x
    rw [mem,mem_clear,show spanOf n tree.rows = 30 by decide +kernel]
    simp [avoids,n,S,tree,Plan.rows,and_assoc,and_comm,and_left_comm]
  have hv : tree.Valid := by simp [tree,Plan.Valid,Plan.rows]
  rw [he,clear_size,← exact_tree]
  exact (root_optimal (n := n) (fun i => by unfold n; omega) tree hv).2 a

theorem result :
    erdos_278.parts.i.answer S = (22:ℝ)/30 ∧
    HasNatDensity {x : ℕ | Covered (fun i : ↥S => i.val) (fun i => (marks i.val : ℤ)) x}
      (erdos_278.parts.i.answer S) := by
  have he := exact_result (S := S) (L := 30) (b := marks) (by simp [S])
    (by decide +kernel) mem bound (by decide +kernel)
  exact he

end Frontier.First
