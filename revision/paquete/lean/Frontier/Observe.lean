import Frontier.Correct

/-!
Sharpness of the arithmetic state. All tests are actual choices of one
residue for each of the prescribed exterior rows.
-/
namespace Frontier
open Finset
open scoped Classical
noncomputable section
variable {I : Type*}

def observe (n : I → ℕ) (s : Finset I) (q : ℕ) (F : Vector) (b : I → ℕ) :=
  ∑ x ∈ range q, if avoids n s b x then F x else 0

def isolate (n : I → ℕ) (s : Finset I) (q : ℕ) (F : Vector) (z : ℕ) :=
  ∑ x ∈ range q, if ∀ i ∈ s, x % n i = z % n i then F x else 0

theorem scalar_dot {d : ℕ} (hd : 0 < d) (p : ℕ) (v w : Vector) :
    (∑ z ∈ range d, v (z % d) * project p d w (z % d)) =
      ∑ x ∈ range p, v (x % d) * w x := by
  calc
    _ = ∑ z ∈ range d, ∑ x ∈ range p, if x % d = z then v z * w x else 0 := by
      apply sum_congr rfl
      intro z hz
      rw [Nat.mod_eq_of_lt (mem_range.mp hz), project, mul_sum]
      apply sum_congr rfl
      intro x _
      split <;> simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_ite_eq, ite_eq_left (mem_range.mpr (Nat.mod_lt _ hd))]

variable [DecidableEq I]

theorem observe_glue {n : I → ℕ} (hn : ∀ i, 0 < n i) {s t : Finset I}
    (hst : Disjoint s t) (a b : I → ℕ) :
    let p := spanOf n s
    let q := spanOf n t
    let d := p.gcd q
    profile n (s ∪ t) 1 (stitch s a b) 0 =
      observe n t q (fun x => profile n s d a (x % d)) b := by
  dsimp only
  let p := spanOf n s
  let q := spanOf n t
  let d := p.gcd q
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (span_pos hn s)
  have he : middle p q 1 = d := Nat.lcm_one_right _
  have hl : p.gcd d = d := Nat.gcd_eq_right (Nat.gcd_dvd_left _ _)
  have hr : q.gcd d = d := Nat.gcd_eq_right (Nat.gcd_dvd_right _ _)
  rw [stitch_profile hn hst (one_dvd _)]
  change combine p q 1 (profile n s (p.gcd (middle p q 1)) a)
    (profile n t (q.gcd (middle p q 1)) b) 0 = _
  unfold combine
  simp only [he, hl, hr]
  rw [project]
  simp only [Nat.mod_one, ↓reduceIte]
  unfold profile observe
  rw [scalar_dot hd]
  apply sum_congr rfl
  intro x _
  by_cases hx : avoids n t b x <;> simp [free, hx]
  rfl

def pin (_n : I → ℕ) (i : I) (b : I → ℕ) (r : ℕ) := Function.update b i r

theorem avoid_pin {s : Finset I} {i : I} (hi : i ∉ s) (n b : I → ℕ) (r x : ℕ) :
    avoids n (insert i s) (pin n i b r) x ↔ x % n i ≠ r % n i ∧ avoids n s b x := by
  have he : ∀ j ∈ s, pin n i b r j = b j := by
    intro j hj
    exact Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) _ _
  unfold avoids
  rw [forall_mem_insert]
  simp only [show pin n i b r i = r from Function.update_self _ _ _]
  exact and_congr_right (fun _ => forall_congr' (fun j => forall_congr' (fun hj => by rw [he j hj])))

theorem skip_letter {k : ℕ} (hk : 0 < k) (x v : ℕ) :
    (∑ r ∈ range k, if x % k ≠ r % k then v else 0) = (k - 1) * v := by
  have h : (∑ r ∈ range k, if x % k ≠ r % k then v else 0) =
      ∑ r ∈ (range k).erase (x % k), v := by
    rw [← filter_ne']
    rw [sum_filter]
    apply sum_congr rfl
    intro r hr
    rw [Nat.mod_eq_of_lt (mem_range.mp hr)]
    exact if_congr ne_comm rfl rfl
  rw [h, sum_const, card_erase_of_mem (mem_range.mpr (Nat.mod_lt _ hk)), card_range, smul_eq_mul]

theorem sum_observe {s : Finset I} {i : I} (hi : i ∉ s)
    (n : I → ℕ) (h : 0 < n i) (q : ℕ) (F : Vector) (b : I → ℕ) :
    (∑ r ∈ range (n i), observe n (insert i s) q F (pin n i b r)) =
      (n i - 1) * observe n s q F b := by
  unfold observe
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases hx : avoids n s b x
  · simp only [avoid_pin hi, hx, and_true, ↓reduceIte]
    exact skip_letter h _ _
  · simp [avoid_pin hi, hx]

def focus (k z : ℕ) (F : Vector) : Vector :=
  fun x => if x % k = z % k then F x else 0

theorem split_observe {s : Finset I} {i : I} (hi : i ∉ s)
    (n : I → ℕ) (q z : ℕ) (F : Vector) (b : I → ℕ) :
    observe n (insert i s) q F (pin n i b z) + observe n s q (focus (n i) z F) b =
      observe n s q F b := by
  unfold observe
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases he : x % n i = z % n i <;> by_cases hx : avoids n s b x <;>
    simp [focus, avoid_pin hi, he, hx]

theorem isolate_step (n : I → ℕ) (s : Finset I) (i : I) (q z : ℕ) (F : Vector) :
    isolate n (insert i s) q F z = isolate n s q (focus (n i) z F) z := by
  unfold isolate
  apply sum_congr rfl
  intro x _
  simp only [forall_mem_insert]
  by_cases he : x % n i = z % n i <;> simp [he, focus]

theorem recover_tests {s : Finset I} {n : I → ℕ} (hn : ∀ i ∈ s, 1 < n i)
    {q : ℕ} {F G : Vector} (h : ∀ b, observe n s q F b = observe n s q G b) (z : ℕ) :
    isolate n s q F z = isolate n s q G z := by
  induction s using Finset.induction_on generalizing F G with
  | empty => simpa [isolate, observe, avoids] using h (fun _ => 0)
  | @insert i s hi ih =>
    have hi' := hn i (mem_insert_self _ _)
    have h₀ (b : I → ℕ) : observe n s q F b = observe n s q G b := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < n i - 1 by omega)
      rw [← sum_observe hi _ (by omega), ← sum_observe hi _ (by omega)]
      exact sum_congr rfl (fun _ _ => h _)
    rw [isolate_step, isolate_step n s i q z G]
    apply ih (fun j hj => hn j (mem_insert_of_mem hj))
    intro b
    apply Nat.add_left_cancel (n := observe n (insert i s) q F (pin n i b z))
    rw [split_observe hi, h₀, h, split_observe hi]

omit [DecidableEq I] in
theorem agree_lcm {n : I → ℕ} {s : Finset I} {x y : ℕ} :
    (∀ i ∈ s, x % n i = y % n i) ↔ x ≡ y [MOD spanOf n s] := by
  constructor
  · intro h
    rcases Nat.le_total x y with hxy|hyx
    · rw [Nat.modEq_iff_dvd' hxy]
      exact lcm_dvd fun i hi => (Nat.modEq_iff_dvd' hxy).mp (h i hi)
    · apply Nat.ModEq.symm
      rw [Nat.modEq_iff_dvd' hyx]
      exact lcm_dvd fun i hi => (Nat.modEq_iff_dvd' hyx).mp (h i hi).symm
  · intro h i hi
    exact h.of_dvd (dvd_lcm hi)

omit [DecidableEq I] in
theorem isolated {n : I → ℕ} {s : Finset I} {z : ℕ} (hz : z < spanOf n s) (F : Vector) :
    isolate n s (spanOf n s) F z = F z := by
  calc
    _ = ∑ x ∈ range (spanOf n s), if x = z then F x else 0 := by
      apply sum_congr rfl
      intro x hx
      exact if_congr (agree_lcm.trans
        ⟨fun h => h.eq_of_lt_of_lt (mem_range.mp hx) hz, fun h => h ▸ Nat.ModEq.refl _⟩) rfl rfl
    _ = F z := by rw [sum_ite_eq', ite_eq_left (mem_range.mpr hz)]

/-- No two vectors on a divisor of the exterior period have all the same responses,
unless a modulus one is present. The list of exterior moduli is fixed. -/
theorem tests_injective {t : Finset I} {n : I → ℕ} (hn : ∀ i ∈ t, 1 < n i)
    {d : ℕ} (hd : d ∣ spanOf n t) {F G : Vector}
    (h : ∀ b, observe n t (spanOf n t) (fun x => F (x % d)) b =
      observe n t (spanOf n t) (fun x => G (x % d)) b)
    {z : ℕ} (hz : z < d) : F z = G z := by
  have hp : 0 < spanOf n t :=
    Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i hi => by have := hn i hi; omega)
  have hz' := hz.trans_le (Nat.le_of_dvd hp hd)
  have hh := recover_tests hn h z
  rw [isolated hz', isolated hz'] at hh
  simpa only [Nat.mod_eq_of_lt hz] using hh

/-- Exact, two-way substitution in every placement of a *fixed* exterior. -/
theorem same_responses_iff {n : I → ℕ} (hn : ∀ i, 0 < n i) {s t : Finset I}
    (hst : Disjoint s t) (ht : ∀ i ∈ t, 1 < n i) (a a' : I → ℕ) :
    (∀ b, profile n (s ∪ t) 1 (stitch s a b) 0 =
          profile n (s ∪ t) 1 (stitch s a' b) 0) ↔
    profile n s ((spanOf n s).gcd (spanOf n t)) a =
    profile n s ((spanOf n s).gcd (spanOf n t)) a' := by
  simp only [observe_glue hn hst]
  constructor
  · intro h
    funext z
    by_cases hz : z < (spanOf n s).gcd (spanOf n t)
    · exact tests_injective ht (Nat.gcd_dvd_right _ _) h hz
    · have hp := Nat.gcd_pos_of_pos_left (spanOf n t) (span_pos hn s)
      unfold profile
      rw [project_out hp hz, project_out hp hz]
  · intro he b
    rw [he]

end
end Frontier
