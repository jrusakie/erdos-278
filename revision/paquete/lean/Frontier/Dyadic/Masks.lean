import Frontier.Probe

/-! Generating exact two-cell prices by distinct high binary digits. -/
namespace Frontier.Dyadic
open Finset
open scoped Classical
noncomputable section

def period (k : ℕ) := 2^(k+1)
def moduli (i : ℕ) := period (i+1)
def score (s : Finset ℕ) (k : ℕ) (u : Vector) (b : ℕ → ℕ) :=
  observe moduli s (period k) (fun x => u (x%2)) b
def high (u : Vector) := max (u 0) (u 1)
def low (u : Vector) := min (u 0) (u 1)

variable {s : Finset ℕ} {k i y t : ℕ}

theorem size (k : ℕ) : 2 ≤ period k := by
  have := Nat.two_pow_pos k
  rw [period,pow_succ]
  omega

theorem divides (hi : i < k) : moduli i ∣ period k := pow_dvd_pow _ (Nat.succ_le_succ hi)

theorem twice (k : ℕ) : period (k+1) = period k + period k := by
  unfold period
  rw [pow_succ 2 (k+1),Nat.mul_two]

theorem parity (k y : ℕ) : (y+period k)%2 = y%2 := by
  rw [period,pow_succ]
  omega

theorem copy (hs : s ⊆ range k) (b : ℕ → ℕ) (y : ℕ) :
    avoids moduli s b (y+period k) ↔ avoids moduli s b y := by
  refine forall_congr' (fun i => forall_congr' fun hi => ?_)
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (divides (mem_range.mp (hs hi))),
    Nat.add_zero,Nat.mod_mod]

theorem double_score (hs : s ⊆ range k) (b : ℕ → ℕ) (u : Vector) :
    score s (k+1) u b = score s k u b + score s k u b := by
  unfold score observe
  rw [twice,sum_range_add]
  congr 1
  apply sum_congr rfl
  intro x _
  simp only [Nat.add_comm (period k),copy hs,parity]

theorem one_mark (hs : s ⊆ range k) (b : ℕ → ℕ) (u : Vector) (r : ℕ) :
    let z := r % period (k+1)
    score (insert k s) (k+1) u (pin moduli k b r) +
      (if avoids moduli s b z then u (z%2) else 0) =
      score s k u b + score s k u b := by
  dsimp only
  have hn : k ∉ s := fun h => (Nat.lt_irrefl k) (mem_range.mp (hs h))
  rw [← double_score hs]
  apply Eq.trans _ (split_observe hn moduli (period (k+1)) r (fun x => u (x%2)) b)
  congr 1
  unfold observe
  have hz := Nat.mod_lt r (show 0 < period (k+1) by have := size (k+1); omega)
  rw [sum_eq_single_of_mem _ (mem_range.mpr hz)]
  · unfold focus moduli
    rw [Nat.mod_mod,ite_eq_left rfl]
  · intro x hx hne
    unfold focus moduli
    rw [Nat.mod_eq_of_lt (mem_range.mp hx),ite_eq_right hne]
    simp

theorem any_mark (hs : s ⊆ range k) (b : ℕ → ℕ) (u : Vector) :
    score s k u b + score s k u b ≤ score (insert k s) (k+1) u b + high u := by
  have h := one_mark hs b u (b k)
  dsimp only [pin] at h
  rw [Function.update_eq_self] at h
  rw [← h]
  apply Nat.add_le_add_left
  split
  · have hh (x : ℕ) : u (x%2) ≤ high u := by
      rcases (show x%2=0 ∨ x%2=1 by omega) with he|he <;> rw [he]
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact hh _
  · exact Nat.zero_le _

theorem good_mark (hs : s ⊆ range k) (hy : y < 2) {b : ℕ → ℕ}
    (hb : avoids moduli s b y) (u : Vector) :
    ∃ c, avoids moduli (insert k s) c y ∧
      score (insert k s) (k+1) u c + u y = score s k u b + score s k u b := by
  have hp := size k
  have hz : y + period k < period (k+1) := by rw [twice]; omega
  have hn : k ∉ s := fun h => (Nat.lt_irrefl k) (mem_range.mp (hs h))
  refine ⟨pin moduli k b (y+period k),?_,?_⟩
  · rw [avoid_pin hn,moduli,Nat.mod_eq_of_lt hz,Nat.mod_eq_of_lt (by omega : y < period (k+1))]
    exact ⟨by omega,hb⟩
  · have h := one_mark hs b u (y+period k)
    dsimp only at h
    rw [Nat.mod_eq_of_lt hz,ite_eq_left ((copy hs b y).mpr hb),parity,Nat.mod_eq_of_lt hy] at h
    exact h

/-- The selected powers remove exactly t units of weight from a chosen
parity and cannot remove more than t units from the two combined. -/
theorem masks (k t : ℕ) (ht : t < 2^k) :
    ∃ s ⊆ range k,
      (∀ u b, 2^k * (u 0 + u 1) ≤ score s k u b + t * high u) ∧
      (∀ u y, y < 2 → ∃ b, avoids moduli s b y ∧
        score s k u b + t * u y = 2^k * (u 0 + u 1)) := by
  induction k generalizing t with
  | zero =>
    have : t = 0 := by rw [pow_zero] at ht; omega
    subst t
    refine ⟨∅,empty_subset _,?_,?_⟩
    · intro u b
      simp [score,observe,period,avoids,sum_range_succ]
    · intro u y _
      refine ⟨fun _ => 0,by simp [avoids],?_⟩
      simp [score,observe,period,avoids,sum_range_succ]
  | succ k ih =>
    rw [pow_succ] at ht
    obtain ⟨s,hs,hl,hr⟩ := ih (t/2) (by omega)
    have hsub : s ⊆ range (k+1) := hs.trans (range_mono (Nat.le_succ _))
    rcases (show t = 2*(t/2) ∨ t = 2*(t/2)+1 by omega) with he|he
    · refine ⟨s,hsub,?_,?_⟩
      · intro u b
        rw [double_score hs,pow_succ',Nat.mul_assoc,he,Nat.mul_assoc]
        have := hl u b
        omega
      · intro u y hy
        obtain ⟨b,hb,h⟩ := hr u y hy
        refine ⟨b,hb,?_⟩
        rw [double_score hs,pow_succ',Nat.mul_assoc,he,Nat.mul_assoc]
        omega
    · refine ⟨insert k s,insert_subset (mem_range.mpr (Nat.lt_succ_self _)) hsub,?_,?_⟩
      · intro u b
        have := hl u b
        have hh := any_mark hs b u
        rw [pow_succ',Nat.mul_assoc,he,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
        omega
      · intro u y hy
        obtain ⟨b,hb,h⟩ := hr u y hy
        obtain ⟨c,hc,h'⟩ := good_mark hs hy hb u
        refine ⟨c,hc,?_⟩
        rw [pow_succ',Nat.mul_assoc,he,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
        omega
end
end Frontier.Dyadic
