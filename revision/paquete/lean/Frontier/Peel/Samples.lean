import Frontier.Peel.Candidates
import Frontier.Compact.Evaluate

/-! Simultaneous performance on all subsets of the original rows.
The normalization is the natural density of the indicated subset. -/
namespace Frontier.Peel
open Finset CongruenceCovering
open scoped Classical
noncomputable section

variable {I : Type*}

def fraction (n a : I → ℕ) (s : Finset I) : ℝ :=
  ((Compact.area n s a).card : ℝ) / spanOf n s

variable {n a b : I → ℕ} {s : Finset I} {i j : I}

theorem sample_density (hn : ∀ i, 0 < n i) (a : I → ℕ) (s : Finset I) :
    HasNatDensity {x : ℕ | ∃ i ∈ s, (x:ℤ) ≡ (a i:ℤ) [ZMOD n i]} (fraction n a s) := by
  let P (x : ℕ) := ∃ i ∈ s, (x:ℤ) ≡ (a i:ℤ) [ZMOD n i]
  have h : tally P (spanOf n s) = (Compact.area n s a).card := by
    unfold tally
    congr 1
    ext x
    simp [Compact.in_area,P,Int.natCast_modEq_iff]
  rw [fraction,← h]
  refine periodic_limit (P := P) (span_pos hn s) ?_
  intro x
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  rw [Int.natCast_modEq_iff,Int.natCast_modEq_iff]
  have hh : spanOf n s + x ≡ x [MOD n i] := by
    rw [Nat.add_modEq_right_iff]
    exact dvd_lcm hi
  exact ⟨fun h => hh.symm.trans h,fun h => hh.trans h⟩

theorem mark_count (hn : ∀ i, 0 < n i) (hi : i ∈ s) (a : I → ℕ) :
    (Compact.mark n s a i).card = spanOf n s / n i := by
  rw [Compact.mark,card_filter]
  exact constant_project (dvd_lcm hi) (Nat.mod_lt (a i) (hn _))

theorem mark_meeting (hn : ∀ i, 0 < n i) (hi : i ∈ s) (hj : j ∈ s) :
    (Compact.mark n s a i ∩ Compact.mark n s a j).Nonempty ↔
      a i ≡ a j [MOD (n i).gcd (n j)] := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
    have hu := (mem_filter.mp h₁).2
    have hv := (mem_filter.mp h₂).2
    exact (hu.symm.of_dvd (Nat.gcd_dvd_left _ _)).trans (hv.of_dvd (Nat.gcd_dvd_right _ _))
  · intro hm
    obtain ⟨x,hx,hy⟩ := Nat.chineseRemainder' hm
    have hp : 0 < spanOf n s := span_pos hn s
    have hh := Nat.mod_modEq x (spanOf n s)
    have hr := mem_range.mpr (Nat.mod_lt x hp)
    exact ⟨_,mem_inter.mpr ⟨mem_filter.mpr ⟨hr,(hh.of_dvd (dvd_lcm hi)).trans hx⟩,
      mem_filter.mpr ⟨hr,(hh.of_dvd (dvd_lcm hj)).trans hy⟩⟩⟩

theorem separate_best (hn : ∀ i, 0 < n i) (h : ¬ a i ≡ a j [MOD (n i).gcd (n j)])
    (b : I → ℕ) :
    fraction n b {i,j} ≤ fraction n a {i,j} ∧
      (fraction n a {i,j} ≤ fraction n b {i,j} ↔ ¬ b i ≡ b j [MOD (n i).gcd (n j)]) := by
  let s : Finset I := {i,j}
  have hi : i ∈ s := mem_insert_self _ _
  have hj : j ∈ s := mem_insert_of_mem (mem_singleton_self _)
  let m := Compact.mark n s
  have hh (c : I → ℕ) :
      (Compact.area n s c).card + (m c i ∩ m c j).card =
      spanOf n s / n i + spanOf n s / n j := by
    have he : Compact.area n s c = m c i ∪ m c j := by
      rw [Compact.area_union]
      simp [s,m]
    rw [he,card_union_add_card_inter,show m = Compact.mark n s from rfl,
      mark_count hn hi,mark_count hn hj]
  have ha : (m a i ∩ m a j).card = 0 := by
    apply Nat.eq_zero_of_not_pos
    rw [card_pos]
    exact fun hm => h ((mark_meeting hn hi hj).mp hm)
  have hc : ¬ b i ≡ b j [MOD (n i).gcd (n j)] ↔ (m b i ∩ m b j).card = 0 := by
    rw [← mark_meeting hn hi hj,← card_pos]
    exact ⟨Nat.eq_zero_of_not_pos,fun h => not_lt_of_ge h.le⟩
  have hp : (0:ℝ) < spanOf n s := Nat.cast_pos.mpr (span_pos hn _)
  have hu := hh a
  have hv := hh b
  change fraction n b s ≤ fraction n a s ∧ (fraction n a s ≤ fraction n b s ↔ _)
  unfold fraction
  rw [div_le_div_iff_of_pos_right hp,div_le_div_iff_of_pos_right hp,Nat.cast_le,Nat.cast_le,hc]
  omega

end
end Frontier.Peel
