import Frontier.Cut.Loss

/-! Upper and lower bounds at the same prefix. For a packable
projection these give a rule requiring no search of tail placements. -/
namespace Frontier.Cut
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [DecidableEq I] {n a : I → ℕ} {s t : Finset I} {d A B K : ℕ}

def Favour (n : I → ℕ) (d : ℕ) (v : Vector) (b : I → ℕ) :=
  ∀ i z, outside d v ((n i).gcd d) (b i) ≤ outside d v ((n i).gcd d) z

omit [DecidableEq I] in
theorem select (hd : 0 < d) (n : I → ℕ) (v : Vector) : ∃ b, Favour n d v b := by
  choose b _ hb using fun i => best_label hd v ((n i).gcd d) (Nat.gcd_dvd_right _ _)
  exact ⟨b,hb⟩

omit [DecidableEq I] in
theorem minimize {v : Vector} {b : I → ℕ} (h : Favour n d v b) (t : Finset I)
    (w c : I → ℕ) : loss n t d v w b ≤ loss n t d v w c :=
  sum_le_sum fun i _ => Nat.mul_le_mul_right (w i) (h i _)

variable (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : (spanOf n s).gcd (spanOf n t) = d)
include hn hst hd

theorem lower {w b : I → ℕ} (a : I → ℕ) (hb : Favour n d (profile n s d a) b)
    (hw : Rates (rest n d) t B w) (u : I → ℕ) :
    (clear n s a).card * B + loss n t d (profile n s d a) w b ≤
      (clear n (s ∪ t) (stitch s a u)).card := by
  have hp : 0 < d := hd ▸ Nat.gcd_pos_of_pos_left _ (span_pos hn s)
  have he : d ∣ spanOf n t := hd ▸ Nat.gcd_dvd_right _ _
  obtain ⟨b',c,hc⟩ := split hn he u
  rw [clear_size n s,profile_total hp,glue hn hst hd]
  apply le_trans (Nat.add_le_add_left (minimize hb t w b') _)
  rw [← charge]
  apply sum_le_sum
  intro y hy
  rw [hc _ (mem_range.mp hy)]
  exact Nat.mul_le_mul_left _ (hw _ (filter_subset _ _) c)

theorem upper (a b c : I → ℕ) (hc : (clear (rest n d) t c).card = B) :
    (clear n (s ∪ t) (stitch s a (labels n t d b c))).card ≤
      (clear n s a).card * B + loss n t d (profile n s d a) (size (rest n d) t) b := by
  have hp : 0 < d := hd ▸ Nat.gcd_pos_of_pos_left _ (span_pos hn s)
  have he : d ∣ spanOf n t := hd ▸ Nat.gcd_dvd_right _ _
  rw [clear_size n s,profile_total hp,glue hn hst hd,← charge]
  apply sum_le_sum
  intro y hy
  rw [cell hn he b c (mem_range.mp hy),← hc]
  exact Nat.mul_le_mul_left _ (lost (positive hn d) (Subset.refl t) _ _)

theorem packed (a b c : I → ℕ) (hb : Favour n d (profile n s d a) b)
    (hc : (clear (rest n d) t c).card = B)
    (ht : B + ∑ i ∈ t, size (rest n d) t i = spanOf (rest n d) t) :
    let k := (clear n s a).card * B + loss n t d (profile n s d a) (size (rest n d) t) b
    (clear n (s ∪ t) (stitch s a (labels n t d b c))).card = k ∧
    ∀ u, k ≤ (clear n (s ∪ t) (stitch s a u)).card := by
  have hl := lower hn hst hd a hb (tight_rates (positive hn d) ht)
  exact ⟨le_antisymm (upper hn hst hd a b c hc) (hl _),hl⟩

end
end Frontier.Cut
