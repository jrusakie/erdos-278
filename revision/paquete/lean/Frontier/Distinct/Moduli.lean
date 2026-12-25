import Frontier.Distinct.Tuning

/-! Distinctness and interface of the two kinds of row. -/
namespace Frontier.Detection
open Finset Grid
open scoped Classical
noncomputable section

variable {C : Type} [DecidableEq C] [Fintype C]
variable {p : C → ℕ} {P d limit : ℕ} {B : Panel C} {F : Tuning}

def Panel.items (B : Panel C) : Finset (C ⊕ Atom) := univ.disjSum B.rows

def Panel.moduli (B : Panel C) (d : ℕ) (p : C → ℕ) (F : Tuning) : C ⊕ Atom → ℕ :=
  Sum.elim (fun i => d * p i) (fun j => j.1 * piece p (B.watch j) * F.t j)

omit [DecidableEq C] in
theorem base_dvd (d : ℕ) (p : C → ℕ) (i : C) : d * p i ∣ volume p d :=
  Nat.mul_dvd_mul (dvd_refl _) (dvd_prod_of_mem p (mem_univ i))

omit [DecidableEq C] in
theorem divides (hB : B.Valid d) (hf : F.Fits B P p limit)
    (i : C ⊕ Atom) (hi : i ∈ B.items) : B.moduli d p F i ∣ volume p d * F.M := by
  rcases mem_disjSum.mp hi with ⟨j,_,rfl⟩|⟨j,hj,rfl⟩
  · exact (base_dvd d p j).trans (dvd_mul_right _ _)
  · exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (hB.1 j hj).1 (piece_dvd _ _)) (hf.divides j hj)

omit [DecidableEq C] in
theorem foreign (hp : Fresh P p) (h₂ : ∀ i, 1 < p i) (hf : F.Fits B P p limit)
    (i : C ⊕ Atom) (hi : i ∈ B.items) : ¬B.moduli d p F i ∣ P := by
  rcases mem_disjSum.mp hi with ⟨j,_,rfl⟩|⟨j,hj,rfl⟩
  · intro hn
    have hc := (hp.away j).of_dvd_left ((dvd_mul_left (p j) d).trans hn)
    exact (h₂ j).ne' ((Nat.coprime_self _).mp hc)
  · intro hn
    have hd : F.r ∣ P := (hf.reads j hj).trans ((dvd_mul_left _ _).trans hn)
    have hc := (hf.away.of_dvd_left (hd.trans (dvd_mul_right _ _))).of_dvd_right
      ((hf.reads j hj).trans (hf.divides j hj))
    exact hf.two.ne' ((Nat.coprime_self _).mp hc)

omit [DecidableEq C] in
theorem base_ne (hd : d ∣ P) (hf : F.Fits B P p limit) (i : C) {j : Atom}
    (hj : j ∈ B.rows) : d * p i ≠ j.1 * piece p (B.watch j) * F.t j := by
  intro he
  have hc : (d*p i).Coprime (F.t j) :=
    ((hf.far hd).of_dvd_left (base_dvd d p i)).of_dvd_right (hf.divides j hj)
  have ht : F.t j ∣ d * p i := he.symm ▸ dvd_mul_left _ _
  have hh : F.r ∣ 1 := ((Nat.coprime_self _).mp (hc.of_dvd_left ht)) ▸ hf.reads j hj
  exact hf.two.ne' (Nat.dvd_one.mp hh)

omit [DecidableEq C] [Fintype C] in
theorem subset_key (hp : Fresh P p) (h₂ : ∀ i, 1 < p i) {s t : Finset C}
    (hs : s.Nonempty) (hst : Disjoint s t) : piece p s ≠ piece p t := by
  obtain ⟨i,hi⟩ := hs
  have hc : (p i).Coprime (piece p t) := Nat.Coprime.prod_right (fun j hj =>
    hp.pair i j (fun he => disjoint_left.mp hst hi (he ▸ hj)))
  intro he
  have hd : p i ∣ piece p t := he ▸ dvd_prod_of_mem p hi
  exact (h₂ i).ne' ((Nat.coprime_self _).mp (hc.of_dvd_right hd))

omit [DecidableEq C] in
theorem reader_gcd (hp : Fresh P p) (hd : d ∣ P) (hB : B.Valid d)
    (hf : F.Fits B P p limit) {j : Atom} (hj : j ∈ B.rows) :
    P.gcd (j.1 * piece p (B.watch j) * F.t j) = j.1 := by
  have hc : P.Coprime (F.t j) :=
    (hf.away.of_dvd_left (dvd_mul_right _ _)).of_dvd_right (hf.divides j hj)
  rw [Nat.gcd_comm,hc.symm.gcd_mul_right_cancel,
    (piece_away hp _).symm.gcd_mul_right_cancel, Nat.gcd_eq_left ((hB.1 j hj).1.trans hd)]

theorem distinct (hP : 0 < P) (hp : Fresh P p) (h₂ : ∀ i, 1 < p i) (hd : d ∣ P)
    (hB : B.Valid d) (hf : F.Fits B P p limit) :
    Set.InjOn (B.moduli d p F) (↑B.items) := by
  intro x hx y hy he
  rcases mem_disjSum.mp hx with ⟨i,_,rfl⟩|⟨i,hi,rfl⟩ <;>
    rcases mem_disjSum.mp hy with ⟨j,_,rfl⟩|⟨j,hj,rfl⟩
  · have heq : p i = p j := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos hd hP) he
    by_cases hij : i = j
    · rw [hij]
    have hc := hp.pair i j hij
    rw [← heq] at hc
    exact ((h₂ i).ne' ((Nat.coprime_self _).mp hc)).elim
  · exact (base_ne hd hf i hj he).elim
  · exact (base_ne hd hf j hi he.symm).elim
  · change i.1 * piece p (B.watch i) * F.t i = j.1 * piece p (B.watch j) * F.t j at he
    have heq : i.1 = j.1 := (reader_gcd hp hd hB hf hi).symm.trans
      ((congrArg (Nat.gcd P) he).trans (reader_gcd hp hd hB hf hj))
    rw [Nat.mul_assoc, Nat.mul_assoc j.1, ← heq,hf.adjusts i hi,hf.adjusts j hj] at he
    have hjp := Nat.pos_of_dvd_of_pos ((hB.1 i hi).1.trans hd) hP
    have hjk := Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt hf.two)
      (Nat.eq_of_mul_eq_mul_left hjp he))
    by_cases hij : i = j
    · rw [hij]
    exact (subset_key hp h₂ (hB.2.1 i hi) (hB.2.2 i hi j hj heq hij) hjk).elim

end
end Frontier.Detection
