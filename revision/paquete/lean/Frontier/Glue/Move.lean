import Frontier.Glue.Solve
import Frontier.Cut.Demands

/-! Local shifts preserve counts in the shared high period, even for
proper subfamilies with smaller periods. -/
namespace Frontier.Glue
open Finset
open scoped Classical
noncomputable section

variable {V : Type*}

variable {r a b : V → ℕ} {t s : Finset V} {x : ℕ}

theorem shift_test (h : s ⊆ t) (ha : ∀ i ∈ s, a i + x ≡ b i [MOD r i]) (y : ℕ) :
    avoids r s a y ↔ avoids r s b ((y+x) % spanOf r t) := by
  refine forall_congr' fun i => forall_congr' fun hi => not_congr ?_
  have hd : r i ∣ spanOf r t := dvd_lcm (h hi)
  rw [Nat.mod_mod_of_dvd _ hd]
  exact ⟨fun he => ((show y ≡ a i [MOD r i] from he).add_right x).trans (ha i hi),
    fun he => Nat.ModEq.add_right_cancel' x ((show y+x ≡ b i [MOD r i] from he).trans (ha i hi).symm)⟩

theorem shift (hr : ∀ i, 0 < r i) (h : s ⊆ t)
    (ha : ∀ i ∈ s, a i + x ≡ b i [MOD r i]) :
    Cut.gap r t s a = Cut.gap r t s b := by
  let M := spanOf r t
  have hp := span_pos hr t
  refine card_bij (fun y _ => (y+x)%M) ?_ ?_ ?_
  · intro y hy
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),(shift_test h ha y).mp (mem_filter.mp hy).2⟩
  · intro y hy z hz he
    exact (Nat.ModEq.add_right_cancel' x (show y+x ≡ z+x [MOD M] from he)).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp hy).1) (mem_range.mp (mem_filter.mp hz).1)
  · intro z hz
    obtain ⟨hl,hh⟩ := mem_filter.mp hz
    let y := (z + opposite M x) % M
    have hc : y+x ≡ z [MOD M] := by
      apply ((Nat.mod_modEq _ M).add_right x).trans
      rw [Nat.add_assoc,Nat.add_comm (opposite _ _) x]
      simpa only [add_zero] using (cancels hp x).add_left z
    have he : (y+x)%M = z := Eq.trans hc (Nat.mod_eq_of_lt (mem_range.mp hl))
    refine ⟨y,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),?_⟩,he⟩
    rw [shift_test h ha]
    exact he.symm ▸ hh

end
end Frontier.Glue
