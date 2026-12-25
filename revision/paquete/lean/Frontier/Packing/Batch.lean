import Frontier.Packing.Scale

/-! A stage grows the period by a fresh prime product. Only
the allowed fibres in the old period are charged. -/
namespace Frontier.Packing
open Finset
open scoped Classical
noncomputable section
variable {P k D q p : ℕ} {a : Vector} {A s T : Finset ℕ}

structure Good (P k q : ℕ) (s : Finset ℕ) : Prop where
  pos : 0 < q
  away : P.Coprime q
  legal : ∀ i ∈ s, i ∣ q
  large : ∀ i ∈ s, k < i

theorem foreign {t : ℕ} (ht : 0 < t) (h : p.Prime) (hl : t < p) :
    t.Coprime p := (h.coprime_iff_not_dvd.mpr fun h' => hl.not_ge (Nat.le_of_dvd ht h')).symm

theorem absent (h : Good P k q s) (hp : p.Prime) (hc : q.Coprime p) (D : ℕ) :
    D*p ∉ s := fun hi => hp.coprime_iff_not_dvd.mp hc.symm
      ((dvd_mul_left _ _).trans (h.legal _ hi))

theorem enlarge (h : Good P k q s) (hd : D ∣ q) (hp : p.Prime)
    (hak : k < p) (hc : P.Coprime p) : Good P k (q*p) (insert (D*p) s) := by
  refine ⟨Nat.mul_pos h.pos hp.pos,h.away.mul_right hc,?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|u
    · exact Nat.mul_dvd_mul hd (dvd_refl _)
    · exact (h.legal _ u).trans (dvd_mul_right _ _)
  · intro i hi
    rcases mem_insert.mp hi with rfl|u
    · exact hak.trans_le (Nat.le_mul_of_pos_left _ (Nat.pos_of_dvd_of_pos hd h.pos))
    · exact h.large _ u

theorem batch (h : Good P k D s) (ha : onCells D A s a)
    (hb : ∀ x ∈ A, x < D) (hne : A.Nonempty)
    (ht : ∀ p ∈ T, p.Prime ∧ k < p ∧ D.Coprime p ∧ P.Coprime p) :
    ∃ (s' : Finset ℕ) (b : Vector), Good P k (D * ∏ p ∈ T, p) s' ∧
      onCells D A s' b ∧ rate s' = rate s + rate T / D ∧
      density (D * ∏ p ∈ T, p) s' b * (A.card + rate T) ≤ density D s a * A.card := by
  induction T using Finset.induction_on with
  | empty => exact ⟨s,a,by simp [rate,h,ha]⟩
  | @insert p T hpt ih =>
    have ht' (z) (hz : z ∈ T) := ht z (mem_insert_of_mem hz)
    obtain ⟨w,c,hw,ha',hr,hu⟩ := ih ht'
    obtain ⟨hp,hk,hD,hP⟩ := ht p (mem_insert_self _ _)
    let q := D * ∏ z ∈ T, z
    have hc : q.Coprime p := by
      apply hD.mul_left
      apply Nat.coprime_prod_left_iff.mpr
      exact fun z hz => (Nat.coprime_primes (ht' _ hz).1 hp).mpr
        (fun he => hpt (he ▸ hz))
    have hd : D ∣ q := dvd_mul_right _ _
    have hn := absent hw hp hc D
    obtain ⟨y,hy,hy'⟩ := heaviest q ha' hne
    have hg := mark hw.pos hp.pos hc hd hw.legal hn c (hb y hy)
    have hR : 0 ≤ rate T := sum_nonneg fun _ _ => by positivity
    have he : D * ∏ z ∈ insert p T, z = q*p := by
      rw [prod_insert hpt,mul_comm p,← mul_assoc]
    have hr' : rate (insert p T) = 1/(p:ℝ) + rate T := sum_insert hpt
    rw [he,hr']
    refine ⟨insert (D*p) w,extend c D q p y,enlarge hw hd hp hk hP,
      thinner hn ha' _ _,?_,(gain hw.pos hp.pos hg hy' hR).trans hu⟩
    rw [show rate (insert (D*p) w) = 1/↑(D*p) + rate w from sum_insert hn,
      hr,Nat.cast_mul]
    ring

end
end Frontier.Packing
