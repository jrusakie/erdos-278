import Frontier.Distinct.Read

/-! Charge each hit separately. Arbitrary assignments may have
intersections. A simultaneous realization has none between readers. -/
namespace Frontier.Detection.Labels
open Finset Grid
open scoped Classical
noncomputable section

variable {C : Type} [DecidableEq C] [Fintype C]
variable {p a : C → ℕ} {P d limit : ℕ} {B : Panel C} {F : Tuning} {W : Labels C}

def bill (W : Labels C) (B : Panel C) (F : Tuning) (d : ℕ) (p : C → ℕ)
    (v : Vector) (j : Atom) :=
  ∑ y ∈ range d, ∑ z ∈ available p W.base W.digit y, ∑ k ∈ range F.M,
    if W.hit B F y z k j then v y else 0

def charges (W : Labels C) (B : Panel C) (F : Tuning) (d : ℕ) (p : C → ℕ) (v : Vector) :=
  ∑ j ∈ B.rows, W.bill B F d p v j

def Apart (W : Labels C) (B : Panel C) (F : Tuning) :=
  ∀ y z k, ∀ i ∈ B.rows, ∀ j ∈ B.rows, W.hit B F y z k i → W.hit B F y z k j → i = j

omit [DecidableEq C] in
theorem avoids_overlap {b : Ink} (hb : Set.InjOn b (↑B.rows)) (hl : ∀ j ∈ B.rows, b j < F.r)
    (hf : F.Fits B P p limit) (a : C → ℕ) : (planned a b).Apart B F := by
  intro _ _ k i hi j hj h₁ h₂
  have he : b i ≡ b j [MOD F.r] :=
    (h₁.2.2.of_dvd (hf.reads _ hi)).symm.trans (h₂.2.2.of_dvd (hf.reads _ hj))
  exact hb hi hj (he.eq_of_lt_of_lt (hl i hi) (hl j hj))

omit [DecidableEq C] [Fintype C] in
theorem charge_point (W : Labels C) (B : Panel C) (F : Tuning) (v : Vector) (y : ℕ)
    (z : C → ℕ) (k : ℕ) :
    let S := (if ∀ j ∈ B.rows, ¬ W.hit B F y z k j then v y else 0) +
              ∑ j ∈ B.rows, if W.hit B F y z k j then v y else 0
    v y ≤ S ∧ (W.Apart B F → S = v y) := by
  by_cases h : ∀ j ∈ B.rows, ¬ W.hit B F y z k j
  · have hh : (∑ j ∈ B.rows, if W.hit B F y z k j then v y else 0) = 0 :=
      sum_eq_zero (fun j hj => ite_eq_right (h j hj))
    simp only [ite_eq_left h, hh, add_zero, le_refl, implies_true, and_self]
  · have hh := h
    push Not at hh
    obtain ⟨i,hi,he⟩ := hh
    dsimp only
    rw [ite_eq_right h,zero_add]
    constructor
    · exact (ite_eq_left he).symm.le.trans (single_le_sum (fun j _ => Nat.zero_le
        (if W.hit B F y z k j then v y else 0)) hi)
    · intro hw
      rw [sum_eq_single_of_mem i hi,ite_eq_left he]
      exact fun j hj hn => ite_eq_right (fun h' => hn (hw y z k j hj i hi h' he))

theorem account (ht : ∀ i, W.digit i < p i) (B : Panel C) (F : Tuning) (d : ℕ) (v : Vector) :
    let S := W.objective B F d p v + W.charges B F d p v
    F.M * total d p W.base v ≤ S ∧ (W.Apart B F → S = F.M * total d p W.base v) := by
  have he : F.M * total d p W.base v =
      ∑ y ∈ range d, ∑ _z ∈ available p W.base W.digit y, ∑ _k ∈ range F.M, v y := by
    rw [total,mul_sum]
    apply sum_congr rfl
    intro y _
    rw [sum_const,sum_const,available_card ht,card_range,smul_eq_mul,smul_eq_mul,load]
    ring
  dsimp only
  rw [he,objective,charges]
  simp only [bill]
  rw [sum_comm (s := B.rows),← sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro y _
    rw [sum_comm (s := B.rows),← sum_add_distrib]
    apply sum_le_sum
    intro z _
    rw [sum_comm (s := B.rows),← sum_add_distrib]
    exact sum_le_sum fun k _ => (charge_point W B F v y z k).1
  · intro hw
    apply sum_congr rfl
    intro y _
    rw [sum_comm (s := B.rows),← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    rw [sum_comm (s := B.rows),← sum_add_distrib]
    exact sum_congr rfl fun k _ => (charge_point W B F v y z k).2 hw

theorem bill_count (W : Labels C) (hf : F.Fits B P p limit) (d : ℕ) (v : Vector) {j : Atom}
    (hj : j ∈ B.rows) :
    W.bill B F d p v j =
      (F.M / F.t j) * ∑ y ∈ range d, if y ≡ W.ink j [MOD j.1] then
        v y * caught p W.base W.digit y (B.watch j) (W.pin j) else 0 := by
  rw [bill,mul_sum]
  apply sum_congr rfl
  intro y _
  by_cases hy : y ≡ W.ink j [MOD j.1]
  · rw [ite_eq_left hy,caught]
    have hm := marker_count (hf.t_pos hj) (hf.divides _ hj) (W.mark j)
    calc
      _ = ∑ z ∈ available p W.base W.digit y, if matchAt (B.watch j) (W.pin j) z then
            F.M / F.t j * v y else 0 := by
        apply sum_congr rfl
        intro z _
        by_cases hz : matchAt (B.watch j) (W.pin j) z
        · rw [ite_eq_left hz,← hm,sum_mul]
          apply sum_congr rfl
          intro k _
          simp only [hit,hy,hz,true_and,ite_mul,one_mul,zero_mul]
        · simp only [hit,hz,false_and,and_false,ite_false,sum_const_zero]
      _ = _ := by rw [← sum_filter,sum_const,smul_eq_mul]; ring
  · simp only [hit,hy,false_and,ite_false,sum_const_zero,mul_zero]

theorem bill_le (ht : ∀ i, W.digit i < p i) (hf : F.Fits B P p limit)
    (d : ℕ) (v : Vector) {j : Atom} (hj : j ∈ B.rows) :
    F.r * F.A * W.bill B F d p v j ≤ F.M * B.part d p W.base v W.ink j := by
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left F.r
    (Nat.le_add_right F.A (piece p (B.watch j))))) ?_
  rw [bill_count W hf d v hj,← Nat.mul_assoc,Nat.mul_comm (F.r * _),hf.weighted hj,
    Nat.mul_assoc,Panel.part]
  apply Nat.mul_le_mul_left
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  split
  · rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (caught_le ht _ _ _ _)
  · rw [mul_zero]

theorem bill_ge (hp : ∀ i, 1 < p i) (hf : F.Fits B P p limit)
    (a : C → ℕ) (c : Ink) (d : ℕ) (v : Vector) {j : Atom} (hj : j ∈ B.rows) :
    F.M * B.part d p a v Prod.snd j ≤
      F.r * (F.A + size p) * (planned a c).bill B F d p v j := by
  have hs : piece p (B.watch j) ≤ size p :=
    Nat.le_of_dvd (size_pos (fun i => Nat.zero_lt_of_lt (hp i))) (piece_dvd _ _)
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left F.r (Nat.add_le_add_left hs _)))
  rw [bill_count (planned a c) hf d v hj,← Nat.mul_assoc,Nat.mul_comm (F.r * _),
    hf.weighted hj,Nat.mul_assoc,Panel.part]
  apply Nat.mul_le_mul_left
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  change (if y ≡ j.2 [MOD j.1] then v y * restored p a y (B.watch j) else 0) ≤
    piece p (B.watch j) * (if y ≡ j.2 [MOD j.1] then
      v y * caught p a (fun _ => 0) y (B.watch j) (fun _ => 1) else 0)
  rw [mul_ite, Nat.mul_left_comm (piece _ _), caught_exact hp, mul_zero]

end
end Frontier.Detection.Labels
