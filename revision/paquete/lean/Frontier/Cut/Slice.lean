import Frontier.Align
import Frontier.Chain
import Frontier.Observe

/-! A cut into a prefix and an arbitrary tail. The high moduli can
interact freely and can coincide. A single set of high labels is used
for all low cells. -/
namespace Frontier.Cut
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} {n a : I → ℕ} {s t : Finset I} {d A B K : ℕ}

theorem positive (hn : ∀ i, 0 < n i) (d : ℕ) (i : I) : 0 < rest n d i :=
  Nat.div_pos (Nat.gcd_le_left d (hn i)) (Nat.gcd_pos_of_pos_left _ (hn i))

theorem span_rest (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n t) :
    spanOf (rest n d) t = spanOf n t / d := by
  apply Nat.dvd_antisymm
  · exact lcm_dvd fun _ hi => rest_dvd hd (dvd_lcm hi)
  · apply Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_dvd_of_pos hd (span_pos hn _))
    rw [Nat.mul_div_cancel' hd]
    apply Finset.lcm_dvd
    intro i hi
    have hu : n i ∣ d * rest n d i := by
      unfold rest
      rw [← Nat.mul_div_assoc d (Nat.gcd_dvd_left _ _),mul_comm d,← Nat.lcm_eq_mul_div]
      exact Nat.dvd_lcm_left _ _
    exact hu.trans (Nat.mul_dvd_mul_left _ (dvd_lcm hi))

def left (d : ℕ) (b : I → ℕ) := fun i => b i % d

def labels (n : I → ℕ) (t : Finset I) (d : ℕ) (b c : I → ℕ) :=
  fun i => pack (spanOf n t) d (b i) (c i)

theorem read (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n t) (b c : I → ℕ) (y z : ℕ) :
    avoids n t (labels n t d b c) (pack (spanOf n t) d y z) ↔
      avoids (rest n d) (slice n t d b y) c z := by
  unfold avoids labels slice
  simp only [mem_filter]
  constructor
  · rintro h i ⟨hi,hb⟩ hc
    exact h i hi ((pack_iff (span_pos hn _) hd (dvd_lcm hi) _ _ _ _).mpr ⟨hb,hc⟩)
  · intro h i hi he
    obtain ⟨hb,hc⟩ := (pack_iff (span_pos hn _) hd (dvd_lcm hi) y (b i) z (c i)).mp he
    exact h i ⟨hi,hb⟩ hc

def gap (r : I → ℕ) (t w : Finset I) (c : I → ℕ) :=
  ((range (spanOf r t)).filter (avoids r w c)).card

theorem cell (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n t) (b c : I → ℕ)
    {x : ℕ} (hx : x < d) :
    profile n t d (labels n t d b c) x =
      gap (rest n d) t (slice n t d b x) c := by
  have hp := span_pos hn t
  rw [profile,project,pack_sum hp hd,gap,span_rest hn hd,card_filter]
  apply sum_congr rfl
  intro z _
  have he (y) (hy : y ∈ range d) : pack (spanOf n t) d y z % d = y :=
    Eq.trans (pack_left hp hd y z) (Nat.mod_eq_of_lt (mem_range.mp hy))
  trans ∑ y ∈ range d, if y = x then free n t (labels n t d b c) (pack (spanOf n t) d y z) else 0
  · apply sum_congr rfl
    intro y hy
    rw [he y hy]
  rw [sum_ite_eq',ite_eq_left (mem_range.mpr hx)]
  unfold free
  exact if_congr (read hn hd b c x z) rfl rfl

theorem split (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n t) (a : I → ℕ) :
    ∃ b c, ∀ x < d, profile n t d a x = gap (rest n d) t (slice n t d b x) c := by
  choose c _ hc using fun i => pack_repr (span_pos hn t) hd (a i)
  have he : profile n t d a = profile n t d (labels n t d (left d a) c) := by
    have hw : free n t a = free n t (labels n t d (left d a) c) := by
      funext y
      unfold free
      apply if_congr _ rfl rfl
      refine forall_congr' fun i => forall_congr' fun hi => ?_
      unfold labels left
      rw [hc, Nat.mod_mod_of_dvd _ (show n i ∣ spanOf n t from dvd_lcm hi)]
    rw [profile,profile,hw]
  rw [he]
  exact ⟨_,_,fun _ hx => cell hn hd (left d a) c hx⟩

end
end Frontier.Cut
