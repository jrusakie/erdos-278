import Frontier.Cut.Rates

/-! A bound in the opposite direction. It becomes exact when the
projected rows can be placed disjointly. -/
namespace Frontier.Cut
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [DecidableEq I] {n a : I → ℕ} {s t : Finset I} {d A B K : ℕ}

def size (n : I → ℕ) (t : Finset I) (i : I) := spanOf n t / n i

theorem lost (hn : ∀ i, 0 < n i) {w : Finset I} (hw : w ⊆ t) (s : Finset I) (c : I → ℕ) :
    gap n t s c ≤ gap n t w c + ∑ i ∈ w \ s, size n t i := by
  let M := spanOf n t
  have he : ∑ i ∈ w \ s, size n t i =
      ∑ x ∈ range M, ∑ i ∈ w \ s, if x % n i = c i % n i then 1 else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    have hu : n i ∣ M := dvd_lcm (hw (mem_sdiff.mp hi).1)
    exact (constant_project hu (Nat.mod_lt (c i) (hn i))).symm
  rw [he,gap,gap,card_filter,card_filter,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases hs : avoids n s c x
  · rw [ite_eq_left hs]
    by_cases hw' : avoids n w c x
    · rw [ite_eq_left hw']; exact Nat.le_add_right _ _
    rw [ite_eq_right hw',zero_add]
    unfold avoids at hw'
    push Not at hw'
    obtain ⟨i,hi,he⟩ := hw'
    have hmem : i ∈ w \ s := mem_sdiff.mpr ⟨hi,fun h => hs _ h he⟩
    exact le_trans (show 1 ≤ if x % n i = c i % n i then 1 else 0 by rw [ite_eq_left he])
      (single_le_sum (f := fun j => if x % n j = c j % n j then 1 else 0)
       (fun _ _ => Nat.zero_le _) hmem)
  · rw [ite_eq_right hs]; exact Nat.zero_le _

omit [DecidableEq I] in
theorem gap_le (n : I → ℕ) (t s : Finset I) (c : I → ℕ) :
    gap n t s c ≤ spanOf n t := (card_le_card (filter_subset _ _)).trans_eq (card_range _)

theorem volume_bound (hn : ∀ i, 0 < n i) (hs : s ⊆ t) (c : I → ℕ) :
    spanOf n t ≤ gap n t s c + ∑ i ∈ s, size n t i := by
  have hl := lost hn hs ∅ c
  have he : gap n t ∅ c = spanOf n t := by rw [gap,card_filter]; simp [avoids]
  rwa [he,sdiff_empty] at hl

theorem tight_rates (hn : ∀ i, 0 < n i) (hm : B + ∑ i ∈ t, size n t i = spanOf n t) :
    Rates n t B (size n t) := by
  intro s hs c
  have hb := volume_bound hn hs c
  have hi := sum_sdiff hs (f := size n t)
  omega

theorem empty_cost (hn : ∀ i, 0 < n i) (hm : MinimumHoles n t B) :
    Rates n t B (fun _ => 0) := by
  refine average_rates hn hm (fun _ _ => .inl rfl)

end
end Frontier.Cut
