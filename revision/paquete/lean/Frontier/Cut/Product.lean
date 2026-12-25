import Frontier.Cut.Defect

/-! Exact converse to the scalar product bound for positive projected
deficits. The quantitative lower bound accounts for nonoptimal prefixes. -/
namespace Frontier.Cut
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [DecidableEq I] {n a : I → ℕ} {s t : Finset I} {d A B K : ℕ}

theorem stitch_self (s : Finset I) (a : I → ℕ) : stitch s a a = a := by
  funext i
  simp [stitch]

variable (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : (spanOf n s).gcd (spanOf n t) = d)
variable (ha : MinimumHoles n s A) (hm : MinimumHoles (rest n d) t B)
include hn hst hd ha hm

theorem excess (hk : Defect n s d A K) (a : I → ℕ) :
    A * B + min B K ≤ (clear n (s ∪ t) a).card := by
  have he := basic hn hst hd hm a a
  rw [stitch_self] at he
  by_cases hb : B = 0
  · simp [hb]
  rcases (ha.1 a).eq_or_lt with heq|hgt
  · obtain ⟨z,hz,h⟩ := surcharge hn hst hd hm (Nat.pos_of_ne_zero hb) a a
    rw [stitch_self,← heq] at h
    exact (Nat.add_le_add_left ((min_le_right B K).trans (hk.1 a heq.symm _ hz)) _).trans h
  · have hh := Nat.mul_le_mul_right B (Nat.succ_le_of_lt hgt)
    rw [Nat.succ_mul] at hh
    exact (Nat.add_le_add_left (min_le_left _ _) _).trans (hh.trans he)

omit ha in
theorem realize (hk : Defect n s d A K) :
    ∃ a, (clear n (s ∪ t) a).card ≤ A * B + K * (spanOf (rest n d) t - B) := by
  obtain ⟨a,hs,z,hz,hk'⟩ := hk.2
  obtain ⟨b,hb⟩ := center hn hst hd hm a hz
  exact ⟨_,by rwa [hs,hk'] at hb⟩

theorem bounds (hk : Defect n s d A K) {H : ℕ} (h : MinimumHoles n (s ∪ t) H) :
    A * B + min B K ≤ H ∧ H ≤ A * B + K * (spanOf (rest n d) t - B) := by
  obtain ⟨a,he⟩ := h.2
  obtain ⟨b,hb⟩ := realize hn hst hd hm hk
  exact ⟨(excess hn hst hd ha hm hk a).trans_eq he,(h.1 b).trans hb⟩

theorem product (h : Together n s d A) : MinimumHoles n (s ∪ t) (A * B) := by
  have hp : 0 < d := hd ▸ Nat.gcd_pos_of_pos_left _ (span_pos hn s)
  obtain ⟨K,hk⟩ := exists_defect hp ha
  have h0 := (zero_iff hk).mpr h
  obtain ⟨a,ha'⟩ := realize hn hst hd hm hk
  have hl (b : I → ℕ) := (Nat.le_add_right (A*B) _).trans (excess hn hst hd ha hm hk b)
  rw [h0,zero_mul,add_zero] at ha'
  exact ⟨hl,a,le_antisymm ha' (hl _)⟩

theorem product_iff (hb : 0 < B) :
    MinimumHoles n (s ∪ t) (A * B) ↔ Together n s d A := by
  refine ⟨fun h => ?_,product hn hst hd ha hm⟩
  have hp : 0 < d := hd ▸ Nat.gcd_pos_of_pos_left _ (span_pos hn s)
  obtain ⟨K,hk⟩ := exists_defect hp ha
  have := (bounds hn hst hd ha hm hk h).1
  apply (zero_iff hk).mp
  omega

omit ha in
theorem one_hole (hs : MinimumHoles n s 1) : MinimumHoles n (s ∪ t) B := by
  have hh := product hn hst hd hs hm (single hn (hd ▸ Nat.gcd_dvd_left _ _) hs)
  rwa [one_mul] at hh

end
end Frontier.Cut
