import Frontier.Layer.Family

/-! Independent certificate for the large-period run.
All integer constants are checked by reduction in the kernel. -/
namespace Frontier.Layer.Large
open Barrier

def Q := 210 * 10^20
def p := 3 * (Q+1)
def q := 5 * (2*Q+1)
def r := 14 * (3*Q+1)
def H := 23337720000000000000001783404000000000000000041160000000000000000000296
def L := 23337720000000000000002037420000000000000000052920000000000000000000420
def labels (i : ℕ) := if i = p then 7 else 0

theorem data_ok : Independent {p,q,r} :=
  independent (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem certified :
    [p,q,r].map row = [6*(Q+1),10*(2*Q+1),28*(3*Q+1)] ∧
    spanOf row {p,q,r} = L ∧ [p,q,r].map labels = [7,0,0] ∧
    MinimumHoles row {p,q,r} H ∧ (clear row {p,q,r} labels).card = H := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · have hut : value p q r = H := by decide +kernel
    rw [← hut]
    exact (triple data_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)).1
  · apply Nat.add_right_cancel (m := p*q)
    rw [equation data_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)]
    decide +kernel

end Frontier.Layer.Large
