import Frontier.Compact.Answer
import Frontier.Examples.First

/-! Running the small-label rule on the three-row obstruction. -/
namespace Frontier.First
open Erdos278 Compact Finset

def order : List ↥S := [⟨2,by decide +kernel⟩,⟨6,by decide +kernel⟩,⟨10,by decide +kernel⟩]

theorem sorted : (univ : Finset ↥S).sort (· ≤ ·) = order := by
  rw [show (univ : Finset ↥S) = order.toFinset by decide +kernel,
    List.toFinset_sort _ (by decide +kernel : order.Nodup)]
  decide +kernel

theorem compact_value : covered_in_period S = 22 ∧ order.map (short_residues S) = [0,1,1] := by
  unfold covered_in_period numerator short_residues sparse trials
  rw [sorted]
  decide +kernel

end Frontier.First
