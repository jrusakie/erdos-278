import Frontier.Cuts.Factors

/-! Move the seeds close together, keeping every pairwise gcd.
Multiples of the differences suffice. -/
namespace Frontier.Cuts
open Finset Six Compact Peel
open scoped Classical
noncomputable section

variable {r N B : ℕ} {F : Fin r → Fin r → Prop} {n a b : Fin r → ℕ}
variable {i j k : Fin r} {e : Fin r × Fin r}

def gap (b : Fin r → ℕ) (e : Fin r × Fin r) := max 1 (b e.1 - b e.2)
def multiplier (b : Fin r → ℕ) := ∏ e, gap b e
def floorSize (r : ℕ) := max 8 (Nat.log 2 (r*r+2*r) + 1)
def digits (r : ℕ) := (r*r+1) * (2*floorSize r) + 1
def offset (b : Fin r → ℕ) := 2^(floorSize r + digits r + 3) * multiplier b
def shift (b : Fin r → ℕ) (i : Fin r) := offset b + b i

theorem floor_bounds (r : ℕ) :
    8 ≤ floorSize r ∧ r*r ≤ 2^floorSize r ∧ 2*r ≤ 2^floorSize r := by
  have hh : r*r+2*r ≤ 2^floorSize r :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le.trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  exact ⟨le_max_left _ _,by omega,by omega⟩

theorem move {x y N : ℕ} (ht : x-y ∣ N) :
    (N+x).gcd (N+y) = x.gcd y := by
  have hh : x.gcd y ∣ N :=
    (Nat.dvd_sub (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y)).trans ht
  have hu : (N+x).gcd (N+y) ∣ N := by
    have hc := Nat.dvd_sub (Nat.gcd_dvd_left (N+x) (N+y)) (Nat.gcd_dvd_right (N+x) (N+y))
    rw [Nat.add_sub_add_left] at hc
    exact hc.trans ht
  exact Nat.dvd_antisymm
    (Nat.dvd_gcd ((Nat.dvd_add_iff_right hu).mpr (Nat.gcd_dvd_left _ _))
      ((Nat.dvd_add_iff_right hu).mpr (Nat.gcd_dvd_right _ _)))
    (Nat.dvd_gcd (Nat.dvd_add hh (Nat.gcd_dvd_left _ _))
      (Nat.dvd_add hh (Nat.gcd_dvd_right _ _)))

theorem gcd_shift (hb : Function.Injective b) (he : i ≠ j) :
    (shift b i).gcd (shift b j) = (b i).gcd (b j) := by
  have hh (u v) (hv : b v < b u) : b u - b v ∣ offset b := by
    have hd : gap b (u,v) ∣ offset b :=
      dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_univ _)) _
    simpa [gap,max_eq_right (show 1 ≤ b u - b v from Nat.sub_pos_of_lt hv)] using hd
  rcases lt_or_gt_of_ne (hb.ne he) with h|h
  · rw [Nat.gcd_comm,Nat.gcd_comm (b i)]
    exact move (hh _ _ h)
  exact move (hh _ _ h)

theorem big (b : Fin r → ℕ) : r*r*(2*2^digits r+2*r) < offset b := by
  obtain ⟨_,h₁,h₂⟩ := floor_bounds r
  have hu : 2^floorSize r ≤ 2^digits r := by
    apply Nat.pow_le_pow_right (by decide)
    unfold digits
    rw [Nat.add_mul,one_mul]
    omega
  have ht := Nat.mul_le_mul h₁ (Nat.add_le_add_left (h₂.trans hu) (2*2^digits r))
  have hp : 0 < multiplier b := prod_pos fun e _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have he : 0 < 2^floorSize r * 2^digits r := by positivity
  apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ hp)
  rw [pow_add,pow_add]
  exact ht.trans_lt (by linarith only [he])

end
end Frontier.Cuts
