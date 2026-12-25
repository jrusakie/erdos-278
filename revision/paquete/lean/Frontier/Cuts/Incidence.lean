import Frontier.Cuts.Model

/-! Local double counting. Count both orientations. Keeping just
pairs not touched by a third row bounds twice the loss from below.
All pairs together bound it from above. -/
namespace Frontier.Cuts
open Finset Six Compact Peel
open scoped Classical
noncomputable section

variable {r N B : ℕ} {F : Fin r → Fin r → Prop} {n a b : Fin r → ℕ}
variable {i j k : Fin r} {e : Fin r × Fin r}

def rows (n b : Fin r → ℕ) (x : ℕ) :=
  univ.filter fun i => x ≡ b i [MOD n i]

def joint (n b : Fin r → ℕ) (e : Fin r × Fin r) :=
  (range (period n)).filter fun x => e ∈ (rows n b x).offDiag

def solo (n b : Fin r → ℕ) (e : Fin r × Fin r) :=
  (joint n b e).filter fun x => (rows n b x).card ≤ 2

theorem mem_rows {x : ℕ} : i ∈ rows n b x ↔ x ≡ b i [MOD n i] := by simp [rows]

theorem at_point {x : ℕ} (hi : i ∈ rows n b x) (hj : j ∈ rows n b x) : Meets n b i j :=
  ((mem_rows.mp hi).symm.of_dvd (Nat.gcd_dvd_left _ _)).trans
    ((mem_rows.mp hj).of_dvd (Nat.gcd_dvd_right _ _))

theorem Model.domain (h : Model F n N B) (a : Fin r → ℕ) (x : ℕ) :
    (rows n (paint a) x).offDiag ⊆ pending F a := by
  rintro ⟨i,j⟩ hh
  obtain ⟨hi,hj,he⟩ := mem_offDiag.mp hh
  exact mem_pending.mpr ⟨he,(h.keep he).mp (at_point hi hj)⟩

theorem single_sum (hn : ∀ i, 0 < n i) (b : Fin r → ℕ) :
    ∑ x ∈ range (period n), (rows n b x).card = ∑ i, period n / n i := by
  simp only [rows,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← card_filter]
  exact mark_count hn hi b

theorem union_sum (n b : Fin r → ℕ) :
    ∑ x ∈ range (period n), (if 0 < (rows n b x).card then 1 else 0) =
      (area n univ b).card := by
  rw [← card_filter]
  congr 1
  ext x
  simp only [mem_filter,mem_range,in_area,card_pos,Finset.Nonempty,rows,period]

theorem Model.pair_sum (h : Model F n N B) (a : Fin r → ℕ) :
    ∑ e ∈ pending F a, (joint n (paint a) e).card =
      ∑ x ∈ range (period n), (rows n (paint a) x).offDiag.card := by
  simp only [joint,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr (h.domain a x)]

theorem Model.solo_sum (h : Model F n N B) (a : Fin r → ℕ) :
    ∑ e ∈ pending F a, (solo n (paint a) e).card =
      ∑ x ∈ range (period n), if (rows n (paint a) x).card ≤ 2 then
        (rows n (paint a) x).offDiag.card else 0 := by
  simp only [solo,joint,filter_filter,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  split
  next hh =>
    simp only [hh,and_true]
    rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr (h.domain a x)]
  next hh => simp [hh]

theorem local_counts (S : Finset (Fin r)) :
    (if S.card ≤ 2 then S.offDiag.card else 0) +
      2 * (if 0 < S.card then 1 else 0) ≤ 2*S.card ∧
    2*S.card ≤ S.offDiag.card + 2 * (if 0 < S.card then 1 else 0) := by
  rw [offDiag_card]
  rcases Nat.lt_or_ge S.card 2 with ht|ht
  · rcases (by omega : S.card = 0 ∨ S.card = 1) with hh|hh <;> simp [hh]
  rcases ht.eq_or_lt with hh|hh
  · simp [← hh]
  have hl := Nat.mul_le_mul_right S.card hh
  rw [ite_eq_right hh.not_ge,ite_eq_left (show 0 < S.card by omega)]
  omega

end
end Frontier.Cuts
