import Frontier.Families
import Mathlib.Data.Finset.Max

/-! All chains of divisors, including chains with repetitions.
Subtraction is truncated. -/
namespace Frontier
open Finset
variable {I : Type*} [DecidableEq I] {n : I → ℕ} {s : Finset I} {k : ℕ}

theorem MinimumHoles.computed (h : MinimumHoles n s k)
    (hn : ∀ i, 0 < n i) {T : Plan I} (ht : T.Valid) (he : T.rows = s) :
    holes n T = k := by
  obtain ⟨hl,hu⟩ := root_optimal hn T ht
  rw [he] at hl hu
  obtain ⟨a,ha⟩ := h.2
  rw [clear_size] at ha
  have hh := h.1 (witness n T)
  rw [clear_size,hl] at hh
  exact le_antisymm ((hu a).trans_eq ha) hh

theorem chain (hn : ∀ i, 0 < n i)
    (hc : ∀ i ∈ s, ∀ j ∈ s, n i ∣ n j ∨ n j ∣ n i) :
    MinimumHoles n s (spanOf n s - ∑ i ∈ s, spanOf n s / n i) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simpa using empty_holes n
    obtain ⟨i,hi,hmax⟩ := exists_max_image s n hs
    let t := s.erase i
    have hl : t ⊂ s := erase_ssubset hi
    have hh := ih t hl (fun j hj k hk => hc j (hl.1 hj) k (hl.1 hk))
    have hd : spanOf n t ∣ n i := by
      apply Finset.lcm_dvd
      intro j hj
      rcases hc j (hl.1 hj) i hi with he|he
      · exact he
      · rw [Nat.le_antisymm (hmax _ (hl.1 hj)) (Nat.le_of_dvd (hn j) he)]
    have he : t ∪ {i} = s := by rw [union_singleton,show insert i t = s from insert_erase hi]
    have hm := hh.append hn i (notMem_erase i s) hd
    have hv : spanOf n s = n i := by
      rw [← he,span_union,span_one,Nat.lcm_eq_right hd]
    have hp : (∑ j ∈ s, n i / n j) =
        1 + n i / spanOf n t * (∑ j ∈ t, spanOf n t / n j) := by
      rw [← add_sum_erase _ _ hi,Nat.div_self (hn i),mul_sum]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      rw [← Nat.mul_div_assoc _ (show n j ∣ spanOf n t from dvd_lcm hj),Nat.div_mul_cancel hd]
    rw [he,Nat.mul_sub,Nat.div_mul_cancel hd,Nat.sub_sub] at hm
    rw [hv,hp,Nat.add_comm 1]
    exact hm

end Frontier
