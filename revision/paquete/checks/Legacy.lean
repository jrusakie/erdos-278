import Frontier.Minimum
import Erdos278

namespace Erdos278

theorem agrees_with_cb4b2f8 (A : Finset ℕ) (hA : ∀ n ∈ A, 0 < n) :
    erdos_278.parts.i.answer A = answer (fun n : ↥A => n.val) :=
  (erdos_278.parts.i A hA).unique
    (erdos_278_max (fun n : ↥A => n.val) (fun i => hA i.val i.property)).2

end Erdos278
