import Frontier.Frozen.Weights
import Frontier.Cut.Demands

/-! A genuine composite separator with zero entries. -/
namespace Frontier.Frozen.Four
open Finset
open scoped Classical
noncomputable section

def rows := ({4,8,12,16,24,48} : Finset ℕ)
def others := ({8,12,16,24,48} : Finset ℕ)
def high := rest Family.size 4
def plan (i : ℕ) := Plan.ofList ([48,24,16,12,8].erase i)

theorem last : 0 < holes high (plan 48) := by decide +kernel

theorem first : 0 < holes high (plan 8) := by decide +kernel
theorem second : 0 < holes high (plan 12) := by decide +kernel
theorem third : 0 < holes high (plan 16) := by decide +kernel
theorem fourth : 0 < holes high (plan 24) := by decide +kernel

theorem meta_data : ∀ i ∈ others, (plan i).rows = others.erase i ∧
    spanOf high (others.erase i) ∣ spanOf high rows := by decide +kernel

theorem essential (i : ℕ) (hi : i ∈ others) (a : Vector) :
    0 < Cut.gap high rows (others.erase i) a := by
  obtain ⟨he,hd⟩ := meta_data _ hi
  have ht : (plan i).Valid := Plan.ofList_valid _ ((by decide : ([48,24,16,12,8] : List ℕ).Nodup).erase _)
  have hn := Cut.positive Family.positive 4
  have hh := (Cut.from_plan hn ht).1 a
  change holes high (plan i) ≤ (clear high (plan i).rows a).card at hh
  rw [he] at hh
  have hp : 0 < holes high (plan i) := by
    simp only [others,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact first
    · exact second
    · exact third
    · exact fourth
    exact last
  rw [Layered.stretch (show ∀ i, 0 < high i from hn) ((erase_subset _ _).trans
    (by decide : others ⊆ rows))]
  exact Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd (span_pos hn _) hd) (span_pos hn _))
    (hp.trans_le hh)

end
end Frontier.Frozen.Four
