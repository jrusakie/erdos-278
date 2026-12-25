import Frontier.Prices

/-! CRT multiplication of a row by a private factor. -/
namespace Frontier.Packing
open Finset
open scoped Classical
noncomputable section
variable {D q p m t : ℕ} {I : Type*}

theorem split (hq : 0 < q) (hp : 0 < p) (hc : q.Coprime p)
    (hm : m ∣ q) (ht : t ∣ p) (x y b c : ℕ) :
    pack (q*p) q x y ≡ pack (q*p) q b c [MOD m*t] ↔
      x ≡ b [MOD m] ∧ y ≡ c [MOD t] := by
  have he : (m*t).gcd q = m := by
    rw [(hc.of_dvd_right ht).symm.gcd_mul_right_cancel,Nat.gcd_eq_left hm]
  rw [pack_iff (Nat.mul_pos hq hp) (Nat.dvd_mul_right _ _) (Nat.mul_dvd_mul hm ht),
    he,Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos hm hq)]

theorem stay (hq : 0 < q) (hp : 0 < p) (hm : m ∣ q) (x y : ℕ) :
    pack (q*p) q x y ≡ x [MOD m] :=
  (pack_left (Nat.mul_pos hq hp) (Nat.dvd_mul_right _ _) x y).of_dvd hm

theorem blocks (hq : 0 < q) (hp : 0 < p) (F : ℕ → ℕ) :
    ∑ w ∈ range (q*p), F w =
      ∑ y ∈ range p, ∑ x ∈ range q, F (pack (q*p) q x y) := by
  rw [pack_sum (Nat.mul_pos hq hp) (Nat.dvd_mul_right q p),Nat.mul_div_cancel_left _ hq]

theorem still (hq : 0 < q) (hp : 0 < p) {s : Finset I} {n : I → ℕ}
    (hn : ∀ i ∈ s, n i ∣ q) (b : I → ℕ) (x y : ℕ) :
    avoids n s b (pack (q*p) q x y) ↔ avoids n s b x := by
  unfold avoids
  exact forall_congr' fun i => forall_congr' fun hi =>
    not_congr (by rw [show pack (q*p) q x y % n i = x % n i from stay hq hp (hn i hi) x y])

def holes (q : ℕ) (s : Finset ℕ) (a : Vector) : ℕ := ∑ x ∈ range q, free id s a x

def onCells (D : ℕ) (A s : Finset ℕ) (a : Vector) :=
  ∀ x, avoids id s a x → x % D ∈ A

theorem heaviest (q : ℕ) {A s : Finset ℕ} {a : Vector} (h : onCells D A s a)
    (hA : A.Nonempty) :
    ∃ b ∈ A, holes q s a ≤ A.card * project q D (free id s a) b := by
  obtain ⟨b,hb,hm⟩ := exists_max_image A (project q D (free id s a)) hA
  refine ⟨b,hb,?_⟩
  have hh : holes q s a = ∑ z ∈ A, project q D (free id s a) z := by
    unfold holes project
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_ite_eq]
    by_cases hx : avoids id s a x
    · rw [ite_eq_left (h x hx)]
    · simp [free,hx]
  rw [hh]
  simpa only [smul_eq_mul] using sum_le_card_nsmul A (project q D (free id s a))
    (project q D (free id s a) b) hm

end
end Frontier.Packing
