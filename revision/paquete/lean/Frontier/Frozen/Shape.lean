import Frontier.Frozen.Critical

/-! Any two fully covered cells use all rows. -/
namespace Frontier.Frozen.Four
open Finset
open scoped Classical
noncomputable section
def V (a : Vector) := profile Family.size rows 4 a
def S (a : Vector) (x : ℕ) := slice Family.size rows 4 a x

theorem divisor : 4 ∣ spanOf Family.size rows := by decide +kernel
theorem shared : ∀ i ∈ rows, (Family.size i).gcd 4 = 4 := by decide +kernel
theorem each {i : ℕ} (hi : i ∈ rows) : i = 4 ∨ i ∈ others :=
  (show ∀ i ∈ rows, i = 4 ∨ i ∈ others by decide) i hi

variable {a : Vector} {x y z i : ℕ}

theorem exclusive (hx : x < 4) (hy : y < 4) (he : x ≠ y)
    (hi : i ∈ S a x) (hj : i ∈ S a y) : False := by
  obtain ⟨hl,hh⟩ := mem_filter.mp hi
  have hc := hh.trans (mem_filter.mp hj).2.symm
  rw [shared _ hl] at hc
  exact he (hc.eq_of_lt_of_lt hx hy)

theorem all_here (hx : x < 4) (hv : V a x = 0) (h₄ : 4 ∉ S a x) :
    others ⊆ S a x := by
  intro i hi
  by_contra hb
  have hu : S a x ⊆ others.erase i := by
    intro j hj
    have hh := each (mem_filter.mp hj).1
    exact mem_erase.mpr ⟨fun h => hb (h ▸ hj),hh.resolve_left (by rintro rfl; exact h₄ hj)⟩
  obtain ⟨c,hc⟩ := Orbit.split_at Family.positive divisor a
  exact ((essential _ hi c).trans_le (Cut.included hu high rows c)).ne
    ((hc _ hx).symm.trans hv).symm

theorem shape (hx : x < 4) (hy : y < 4) (he : x ≠ y)
    (hu : V a x = 0) (hv : V a y = 0)
    (hz : z < 4) (hxz : x ≠ z) (hyz : y ≠ z) : V a z = 12 := by
  have ha : S a z = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hl := fun hj => exclusive hx hz hxz hj hi
    have hr := fun hj => exclusive hy hz hyz hj hi
    rcases each (mem_filter.mp hi).1 with rfl|hb
    · exact exclusive hx hy he (all_here hx hu hl (by decide : 8 ∈ others))
        (all_here hy hv hr (by decide : 8 ∈ others))
    have hj : 4 ∈ S a x := by_contra fun h => hl (all_here hx hu h hb)
    have hk : 4 ∈ S a y := by_contra fun h => hr (all_here hy hv h hb)
    exact exclusive hx hy he hj hk
  obtain ⟨c,hc⟩ := Orbit.split_at Family.positive divisor a
  refine (hc _ hz).trans ?_
  change Cut.gap high rows (S a z) c = 12
  rw [ha,Cut.gap,show spanOf high rows = 12 by decide +kernel]
  rw [filter_true_of_mem (by intro x _; simp [avoids]),card_range]

end
end Frontier.Frozen.Four
