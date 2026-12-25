import Frontier.Cut.Band

/-! At most one low cell can activate every row. If the high system
has positive minimum, every other cell costs at least one extra hole. -/
namespace Frontier.Cut
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [DecidableEq I] {n a : I → ℕ} {s t : Finset I} {d A B K : ℕ}

theorem unique_full (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n t) (b : I → ℕ)
    {x y : ℕ} (hx : x < d) (hy : y < d)
    (hx' : t ⊆ slice n t d b x) (hy' : t ⊆ slice n t d b y) : x = y := by
  let m := fun i => (n i).gcd d
  have hh : (spanOf n (∅ ∪ t)).gcd d ∣ spanOf m t :=
    gcd_union_cap hn (by simp) (fun _ hi => dvd_lcm hi)
  rw [empty_union,Nat.gcd_eq_right hd] at hh
  have he : x ≡ y [MOD spanOf m t] := by
    apply agree_lcm.mp
    intro i hi
    exact (mem_filter.mp (hx' hi)).2.trans (mem_filter.mp (hy' hi)).2.symm
  exact (he.of_dvd hh).eq_of_lt_of_lt hx hy

theorem sole (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n t) (b : I → ℕ) :
    ∃ z < d, ∀ x < d, x ≠ z → (t \ slice n t d b x).Nonempty := by
  by_cases hh : ∃ z < d, t ⊆ slice n t d b z
  · obtain ⟨z,hz,h⟩ := hh
    exact ⟨z,hz,fun x hx he => sdiff_nonempty.mpr fun h' => he (unique_full hn hd b hx hz h' h)⟩
  · exact ⟨0,Nat.pos_of_dvd_of_pos hd (span_pos hn _),fun x hx _ =>
      sdiff_nonempty.mpr fun h => hh ⟨x,hx,h⟩⟩

theorem premium (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n t)
    (hm : MinimumHoles (rest n d) t B) (hb : 0 < B) (a : I → ℕ) :
    ∃ z < d, ∀ y < d, B + (if y = z then 0 else 1) ≤ profile n t d a y := by
  obtain ⟨b,c,hc⟩ := split hn hd a
  obtain ⟨z,hz,hu⟩ := sole hn hd b
  refine ⟨z,hz,?_⟩
  intro y hy
  rw [hc _ hy]
  have hw := one_rate (positive hn d) hm hb _ (filter_subset (fun i => y ≡ b i [MOD (n i).gcd d]) t) c
  apply le_trans _ hw
  apply Nat.add_le_add_left
  split
  · exact Nat.zero_le _
  · next h => simpa [slice] using card_pos.mpr (hu y hy h)

omit [DecidableEq I] in
theorem focus_on (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n t)
    (hm : MinimumHoles (rest n d) t B) (z : ℕ) :
    ∃ b, ∀ y < d, profile n t d b y ≤
      B + (if y = z then 0 else spanOf (rest n d) t - B) := by
  obtain ⟨c,hc⟩ := hm.2
  refine ⟨labels n t d (fun _ => z) c, ?_⟩
  intro y hy
  rw [cell hn hd _ _ hy]
  by_cases h : y = z
  · subst y
    have he : slice n t d (fun _ => z) z = t := by
      exact filter_true_of_mem (fun _ _ => Nat.ModEq.refl _)
    rw [he,ite_eq_left rfl,add_zero,← hc]
    exact le_rfl
  · rw [ite_eq_right h]
    exact le_trans (gap_le _ _ _ _) (by omega)

end
end Frontier.Cut
