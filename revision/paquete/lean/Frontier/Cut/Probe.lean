import Frontier.Cut.Product

/-! A scalar measurement by one new modulus larger than all the old
ones. There is no primality or coprimality oracle in its construction. -/
namespace Frontier.Cut
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [DecidableEq I] {n a : I → ℕ} {s t : Finset I} {d A B K : ℕ}

theorem singleton_min (hn : ∀ i, 0 < n i) (i : I) :
    MinimumHoles n {i} (n i - 1) := by
  have hh := chain (s := ({i} : Finset I)) hn (by simp)
  rwa [span_one,sum_singleton,Nat.div_self (hn _)] at hh

omit [DecidableEq I] in
theorem probe_gcd {p : ℕ} (h : d ∣ p) : p.gcd (d * (p+1)) = d := by
  apply Nat.dvd_antisymm _ (Nat.dvd_gcd h (Nat.dvd_mul_right _ _))
  have hl := Nat.gcd_dvd_left p (d * (p+1))
  have hr := Nat.gcd_dvd_right p (d * (p+1))
  have ha := Nat.dvd_sub hr (hl.trans (Nat.dvd_mul_left p d))
  rwa [Nat.mul_add,Nat.mul_one,Nat.add_sub_cancel_left] at ha

theorem measure (hn : ∀ i, 0 < n i) (ha : MinimumHoles n s A) (hk : Defect n s d A K)
    {i : I} (hi : i ∉ s) (hg : (spanOf n s).gcd (n i) = d)
    (hl : K ≤ n i / d - 1) :
    MinimumHoles n (s ∪ {i}) (A * (n i / d - 1) + K) := by
  let R := rest n d
  have hd : d ∣ n i := hg ▸ Nat.gcd_dvd_right _ _
  have he : R i = n i / d := by simp only [R,rest,Nat.gcd_eq_right hd]
  have hp := positive hn d i
  have hm := singleton_min (positive hn d) i
  have hst : Disjoint s {i} := by simp [hi]
  have hg' : (spanOf n s).gcd (spanOf n {i}) = d := by rwa [span_one]
  change rest n d i = _ at he
  rw [← he] at hl ⊢
  have hu := realize hn hst hg' hm hk
  rw [span_one,show rest n d i - (rest n d i - 1) = 1 from by omega,mul_one] at hu
  obtain ⟨b,hb⟩ := hu
  have hv := excess hn hst hg' ha hm hk
  simp only [min_eq_right hl] at hv
  exact ⟨hv,b,le_antisymm hb (hv _)⟩

theorem calibrate (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n s)
    (ha : MinimumHoles n s A) (hk : Defect n s d A K)
    {i : I} (hi : i ∉ s) (he : n i = d * (spanOf n s + 1)) :
    spanOf n s < n i ∧ (spanOf n s).gcd (n i) = d ∧
    MinimumHoles n (s ∪ {i}) (A * spanOf n s + K) := by
  have hpos := Nat.pos_of_dvd_of_pos hd (span_pos hn s)
  have hg : (spanOf n s).gcd (n i) = d := by rw [he,probe_gcd hd]
  have hq : n i / d - 1 = spanOf n s := by rw [he,Nat.mul_div_cancel_left _ hpos,Nat.add_sub_cancel]
  have hl : K ≤ n i / d - 1 := hq.symm ▸ ((defect_le hk).1.trans (defect_le hk).2)
  have hu := measure hn ha hk hi hg hl
  rw [hq] at hu
  refine ⟨?_,hg,hu⟩
  rw [he]
  exact (Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_left _ hpos)

end
end Frontier.Cut
