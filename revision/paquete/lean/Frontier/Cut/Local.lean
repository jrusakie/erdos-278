import Frontier.Cut.Cell

/-! A two-sided quantitative test at an arbitrary prefix placement. -/
namespace Frontier.Cut
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} {n a : I → ℕ} {s t : Finset I} {d A B K : ℕ}

def off (n : I → ℕ) (s : Finset I) (d : ℕ) (a : I → ℕ) (z : ℕ) :=
  outside d (profile n s d a) d z

theorem scalar (n : I → ℕ) (s : Finset I) (a : I → ℕ) {z : ℕ} (hz : z < d) (B k : ℕ) :
    (∑ y ∈ range d, profile n s d a y * (B + if y = z then 0 else k)) =
    (clear n s a).card * B + off n s d a z * k := by
  rw [clear_size n s,profile_total (Nat.zero_lt_of_lt hz)]
  simp only [Nat.mul_add,sum_add_distrib,sum_mul,off,outside]
  congr 1
  apply sum_congr rfl
  intro y hy
  by_cases he : y = z
  · subst y
    simp [Nat.ModEq.refl]
  · have hh : ¬ y ≡ z [MOD d] := fun h => he (h.eq_of_lt_of_lt (mem_range.mp hy) hz)
    rw [ite_eq_right he, ite_eq_right hh]

variable [DecidableEq I]
variable (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : (spanOf n s).gcd (spanOf n t) = d)
variable (hm : MinimumHoles (rest n d) t B)
include hn hst hd hm

theorem basic (a b : I → ℕ) :
    (clear n s a).card * B ≤ (clear n (s ∪ t) (stitch s a b)).card := by
  have hp : 0 < d := hd ▸ Nat.gcd_pos_of_pos_left _ (span_pos hn s)
  obtain ⟨z,hz⟩ := select hp n (profile n s d a)
  exact (Nat.le_add_right _ _).trans (lower hn hst hd a hz (empty_cost (positive hn d) hm) b)

theorem surcharge (hb : 0 < B) (a b : I → ℕ) :
    ∃ z < d, (clear n s a).card * B + off n s d a z ≤
      (clear n (s ∪ t) (stitch s a b)).card := by
  have he : d ∣ spanOf n t := hd ▸ Nat.gcd_dvd_right _ _
  obtain ⟨z,hz,hb'⟩ := premium hn he hm hb b
  refine ⟨z,hz,?_⟩
  rw [glue hn hst hd,← mul_one (off _ _ _ _ _), ← scalar _ _ _ hz]
  exact sum_le_sum fun y hy => Nat.mul_le_mul_left _ (hb' _ (mem_range.mp hy))

theorem center (a : I → ℕ) {z : ℕ} (hz : z < d) :
    ∃ b, (clear n (s ∪ t) (stitch s a b)).card ≤
      (clear n s a).card * B + off n s d a z * (spanOf (rest n d) t - B) := by
  have he : d ∣ spanOf n t := hd ▸ Nat.gcd_dvd_right _ _
  obtain ⟨b,hb⟩ := focus_on hn he hm z
  refine ⟨b,?_⟩
  rw [glue hn hst hd,← scalar _ _ _ hz]
  exact sum_le_sum fun y hy => Nat.mul_le_mul_left _ (hb _ (mem_range.mp hy))

end
end Frontier.Cut
