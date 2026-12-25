import Frontier.Distinct.Panel

/-! A reader which fixes letters on coordinates of product J pays a
factor 1/J. Use the extra modulus r (1 + A/J) to replace J by A+J.
The other factors need not be mutually coprime. -/
namespace Frontier.Detection
open Finset Grid
open scoped Classical
noncomputable section

structure Tuning where
  r : ℕ
  A : ℕ
  M : ℕ
  t : Atom → ℕ

namespace Tuning
variable {C : Type} [Fintype C]
structure Fits (F : Tuning) (B : Panel C) (P : ℕ) (p : C → ℕ) (limit : ℕ) : Prop where
  many : B.rows.card < F.r
  two : 1 < F.r
  large : limit * size p < F.A
  pos : 0 < F.M
  away : (P * size p).Coprime F.M
  reads : ∀ j ∈ B.rows, F.r ∣ F.t j
  divides : ∀ j ∈ B.rows, F.t j ∣ F.M
  adjusts : ∀ j ∈ B.rows, piece p (B.watch j) * F.t j = F.r * (F.A + piece p (B.watch j))

variable {p : C → ℕ} {P d limit : ℕ} {B : Panel C} {F : Tuning}

theorem tune (B : Panel C) (hP : 0 < P) (hp : ∀ i, 0 < p i) (limit : ℕ) :
    ∃ F : Tuning, F.Fits B P p limit := by
  let Q := size p
  let D := P * Q
  have hQ : 0 < Q := size_pos hp
  have hD : 0 < D := Nat.mul_pos hP hQ
  let r := D * (B.rows.card+1) + 1
  let L := D * (limit+1)
  let A := L * Q
  let J := fun j => piece p (B.watch j)
  let t := fun j => r * (D * ((limit+1) * (Q / J j)) + 1)
  let M := ∏ j ∈ B.rows, t j
  have hr : B.rows.card+1 < r := Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ hD)
  have ht (j : Atom) : 0 < t j := Nat.mul_pos (by omega) (by omega)
  refine ⟨⟨r,A,M,t⟩,by change B.rows.card < r; omega,by change 1 < r; omega,?_,?_,?_,fun j _ => Nat.dvd_mul_right _ _,
    fun j hj => dvd_prod_of_mem t hj,?_⟩
  · have hl : limit < L := (Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_left _ hD)
    exact Nat.mul_lt_mul_of_pos_right hl hQ
  · exact Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr (fun j _ => (ht j).ne'))
  · change D.Coprime M
    apply Nat.Coprime.prod_right
    intro j _
    simp only [t, r, Nat.coprime_mul_iff_right, Nat.coprime_mul_left_add_right,
      and_self]
    exact Nat.coprime_one_right _
  · intro j _
    have hj : Q / J j * J j = Q := Nat.div_mul_cancel (piece_dvd p _)
    change J j * (r * (D * ((limit+1) * (Q / J j)) + 1)) = r * (D * (limit+1) * Q + J j)
    calc
      _ = r * (D * (limit+1) * (Q / J j * J j) + J j) := by ring
      _ = _ := by rw [hj]

theorem Fits.t_pos (hf : F.Fits B P p limit) {j : Atom} (hj : j ∈ B.rows) :
    0 < F.t j := Nat.pos_of_dvd_of_pos (hf.divides j hj) hf.pos

theorem Fits.weighted (hf : F.Fits B P p limit) {j : Atom} (hj : j ∈ B.rows) :
    (F.M / F.t j) * (F.r * (F.A + piece p (B.watch j))) = F.M * piece p (B.watch j) := by
  rw [← hf.adjusts j hj, Nat.mul_comm (piece _ _), ← Nat.mul_assoc,
    Nat.div_mul_cancel (hf.divides j hj)]

theorem Fits.shared (hf : F.Fits B P p limit) (hp : Fresh P p) (hd : d ∣ P) :
    P.gcd (volume p d * F.M) = d := by
  rw [Nat.gcd_comm,(hf.away.of_dvd_left (dvd_mul_right P (size p))).symm.gcd_mul_right_cancel,
    Nat.gcd_comm, hp.shared hd]

theorem Fits.far (hf : F.Fits B P p limit) (hd : d ∣ P) :
    (volume p d).Coprime F.M :=
  hf.away.of_dvd_left (Nat.mul_dvd_mul hd (dvd_refl (size p)))

/-- The integer gap matters. Without compensation the two inequalities
on gains would compare differently weighted scores. -/
theorem lexical {Q r A M a b x y G H : ℕ}
    (hm : 0 < M) (hq : 0 < Q) (hr : 0 < r)
    (hl : y * Q < A)
    (hb : M * x ≤ r * (A+Q) * G) (hc : r * A * H ≤ M * y)
    (h : M * b + G ≤ M * a + H) :
    b ≤ a ∧ (b = a → x ≤ y) := by
  have hy : y < A := (Nat.le_mul_of_pos_right _ hq).trans_lt hl
  have hh : H < M := by
    apply Nat.lt_of_mul_lt_mul_left (a := r*A)
    refine hc.trans_lt ?_
    rw [Nat.mul_comm M]
    exact Nat.mul_lt_mul_of_pos_right (hy.trans_le (Nat.le_mul_of_pos_left _ hr)) hm
  constructor
  · by_contra! h'
    have hz := Nat.mul_le_mul_left M (show a+1 ≤ b from h')
    rw [Nat.mul_add,Nat.mul_one] at hz
    omega
  · rintro rfl
    have hg : G ≤ H := Nat.le_of_add_le_add_left h
    have hxy : A*x ≤ (A+Q)*y := by
      apply Nat.le_of_mul_le_mul_left _ hm
      calc
        _ = A * (M*x) := by ring
        _ ≤ A * (r * (A+Q) * G) := Nat.mul_le_mul_left _ hb
        _ ≤ A * (r * (A+Q) * H) := Nat.mul_le_mul_left _
          (Nat.mul_le_mul_left _ hg)
        _ = (A+Q)*(r*A*H) := by ring
        _ ≤ (A+Q)*(M*y) := Nat.mul_le_mul_left _ hc
        _ = _ := by ring
    by_contra! hn
    have he := (Nat.mul_le_mul_left A (show y+1 ≤ x from hn)).trans hxy
    rw [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.mul_comm Q] at he
    omega

end Tuning
end
end Frontier.Detection
