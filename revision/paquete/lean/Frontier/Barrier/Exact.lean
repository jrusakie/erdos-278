import Frontier.Barrier.Unique
import Frontier.Barrier.Menu

/-! Exact width of the ordered table for every independent prefix.
For one reoptimized row, a universal menu needs at most one entry per
unordered bipartition. Special prefixes attain that upper bound. -/
namespace Frontier.Barrier
open Finset
open scoped Classical
noncomputable section

variable {s a b : Finset ℕ} {x y : ℕ → ℕ} {T : Plan ℕ}

theorem first_side (ha : a ⊆ s) : cut s (assignment a) 0 = a := by
  ext p
  unfold cut
  rw [Finset.mem_filter]
  unfold assignment
  by_cases hp : p ∈ a
  · simp [hp,ha hp]
  · simp [hp]

theorem same_cut (hi : Independent s) (hs : s.Nonempty)
    (he : cut s x 0 = cut s y 0) : profile row s 2 x = profile row s 2 y := by
  funext z
  by_cases hz : z < 2
  · rw [cut_cost hi hs x hz,cut_cost hi hs y hz]
    have h' := congrArg (fun t => s \ t) he
    rw [cut_complement _ _ (by decide : 0 < 2),cut_complement _ _ (by decide : 0 < 2)] at h'
    rcases (show z=0 ∨ z=1 by omega) with rfl|rfl
    · exact congrArg _ he
    · exact congrArg _ h'
  · unfold profile
    rw [project_out (by decide : 0 < 2) hz,project_out (by decide : 0 < 2) hz]

theorem cut_below (hi : Independent s) (hs : s.Nonempty)
    (h : Below 2 (profile row s 2 x) (profile row s 2 y)) :
    cut s x 0 = cut s y 0 := by
  have h₀ := h 0 (by decide)
  have h₁ := h (1-0) (by decide)
  rw [cut_cost hi hs x (by decide : 0 < 2),cut_cost hi hs y (by decide : 0 < 2)] at h₀
  rw [cut_cost hi hs x (by decide : 1-0 < 2),cut_cost hi hs y (by decide : 1-0 < 2),
    ← cut_complement _ _ (by decide : 0 < 2),← cut_complement _ _ (by decide : 0 < 2)] at h₁
  apply identify hi (filter_subset _ _) (filter_subset _ _)
  by_contra he
  have hp : 0 < part s (s \ cut s x 0) := Nat.cast_pos (α := ℝ) |>.mp (part_pos hi _)
  have ht := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne h₀ he) hp
  have hr := ht.trans_le (Nat.mul_le_mul_left _ h₁)
  rw [product,product] at hr
  exact (Nat.lt_irrefl _ hr)

theorem exact_width (hi : Independent s) (hs : s.Nonempty)
    (ht : T.Valid) (he : T.rows = s) :
    (table row T 2).length = 2^s.card := by
  have hd : 2 ∣ spanOf row T.rows := he.symm ▸ even_period hs
  apply le_antisymm
  · have h := width_le pos ht hd (fun t : ↥s.powerset => assignment t.val)
    rw [Fintype.card_coe,card_powerset] at h
    apply h
    intro x
    have hc : cut s x 0 ⊆ s := filter_subset _ _
    refine ⟨⟨cut s x 0,mem_powerset.mpr hc⟩,?_⟩
    rw [he,same_cut hi hs (first_side hc : cut s (assignment (cut s x 0)) 0 = cut s x 0)]
    exact Below.refl 2 _
  · let U := (table row T 2).toFinset
    have hu : s.powerset ⊆ U.image (fun z => cut s z.lab 0) := by
      intro a ha
      obtain ⟨z,hz,hb⟩ := complete pos T hd (assignment a)
      rw [sound pos T ht hd hz,he] at hb
      exact mem_image.mpr ⟨z,List.mem_toFinset.mpr hz,
        (cut_below hi hs hb).trans (first_side (mem_powerset.mp ha))⟩
    rw [← card_powerset]
    exact (card_le_card hu).trans (card_image_le.trans (List.toFinset_card_le _))

end
end Frontier.Barrier
