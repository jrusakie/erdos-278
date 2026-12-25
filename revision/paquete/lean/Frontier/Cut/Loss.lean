import Frontier.Cut.Volume

/-! Charges per omitted row. One shared remainder minimizes the charge
for all occurrences of its modulus on the low side. -/
namespace Frontier.Cut
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} {n a : I → ℕ} {s t : Finset I} {d A B K : ℕ}

def outside (d : ℕ) (v : Vector) (e z : ℕ) :=
  ∑ y ∈ range d, if y ≡ z [MOD e] then 0 else v y

def loss (n : I → ℕ) (t : Finset I) (d : ℕ) (v : Vector) (w b : I → ℕ) :=
  ∑ i ∈ t, outside d v ((n i).gcd d) (b i) * w i

theorem unused (d : ℕ) (v : Vector) (e z : ℕ) :
    outside d v e z + project d e v (z % e) = ∑ y ∈ range d, v y := by
  rw [outside,project,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  unfold Nat.ModEq
  by_cases h : y % e = z % e <;> simp [h]

theorem removed (hd : 0 < d) {e : ℕ} (he : e ∣ d) (n : I → ℕ) (s : Finset I) (a : I → ℕ)
    (z : ℕ) :
    outside d (profile n s d a) e z + profile n s e a (z%e) = (clear n s a).card := by
  have hh := congrFun (project_project (p := spanOf n s) hd he (free n s a)) (z % e)
  rw [clear_size,profile_total hd, ← unused d (profile n s d a) e z]
  unfold profile
  rw [hh]

theorem total_outside (hd : 0 < d) (n : I → ℕ) (s : Finset I) (a : I → ℕ)
    (z : ℕ) : outside d (profile n s d a) d z ≤ (clear n s a).card :=
  Nat.le.intro (removed hd (dvd_refl _) n s a z)

theorem best_label (hd : 0 < d) (v : Vector) (e : ℕ) (he : e ∣ d) :
    ∃ z < e, ∀ b, outside d v e z ≤ outside d v e b := by
  have hp := Nat.pos_of_dvd_of_pos he hd
  obtain ⟨z,hz,hb⟩ := exists_min_image (range e) (outside d v e) (nonempty_range_iff.mpr hp.ne')
  refine ⟨z,mem_range.mp hz,fun b => (hb (b%e) (mem_range.mpr (Nat.mod_lt _ hp))).trans_eq ?_⟩
  have h := unused d v e (b%e)
  rw [Nat.mod_mod] at h
  exact Nat.add_right_cancel (h.trans (unused d v e b).symm)

variable [DecidableEq I]

theorem charge (n : I → ℕ) (t : Finset I) (d B : ℕ) (v : Vector) (w b : I → ℕ) :
    (∑ y ∈ range d, v y * (B + ∑ i ∈ t \ slice n t d b y, w i)) =
    (∑ y ∈ range d, v y) * B + loss n t d v w b := by
  simp only [Nat.mul_add,sum_add_distrib,sum_mul,loss]
  congr 1
  simp only [outside,sum_mul]
  rw [sum_comm (s := t)]
  apply sum_congr rfl
  intro y _
  have he : t \ slice n t d b y = t.filter (fun i => ¬ y ≡ b i [MOD (n i).gcd d]) := by
    ext i
    simp [slice]
    exact fun h => Or.inl h
  rw [he,mul_sum,sum_filter]
  apply sum_congr rfl
  intro i _
  split <;> simp_all only [ite_eq_left,Nat.zero_mul,not_not]

theorem glue (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : (spanOf n s).gcd (spanOf n t) = d) (a b : I → ℕ) :
    (clear n (s ∪ t) (stitch s a b)).card =
      ∑ y ∈ range d, profile n s d a y * profile n t d b y := by
  subst d
  let p := spanOf n s
  let q := spanOf n t
  let k := p.gcd q
  have he : middle p q 1 = k := Nat.lcm_one_right _
  have hl : p.gcd k = k := Nat.gcd_eq_right (Nat.gcd_dvd_left _ _)
  have hr : q.gcd k = k := Nat.gcd_eq_right (Nat.gcd_dvd_right _ _)
  rw [clear_size,stitch_profile hn hst (one_dvd _)]
  change combine p q 1 (profile n s (p.gcd (middle p q 1)) a)
    (profile n t (q.gcd (middle p q 1)) b) 0 = _
  unfold combine
  simp only [he,hl,hr,project,Nat.mod_one,↓reduceIte]
  apply sum_congr rfl
  intro y hy
  rw [Nat.mod_eq_of_lt (mem_range.mp hy)]

end
end Frontier.Cut
