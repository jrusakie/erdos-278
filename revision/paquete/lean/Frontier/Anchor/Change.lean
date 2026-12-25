import Frontier.Anchor.Single
namespace Frontier.Anchor
open Finset Orbit
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
theorem small (h : Single n s d A) (i : I) : number A i < d := by
  by_cases hi : i ∈ A
  · rw [number,dite_eq_left hi]
    have hh := ((Fintype.equivFin ↥A) ⟨i,hi⟩).isLt
    exact (Nat.succ_le_of_lt (hh.trans_eq (Fintype.card_coe _))).trans_lt
      (by have := h.fill; omega)
  rw [number,dite_eq_right hi]
  exact h.privatePart.dpos

theorem single_sum (h : Single n s d A) (hi : i ∈ s)
    (hb : b i < d) (ha : ∀ k ∈ s.erase i, b k = a k) :
    (clear n s b).card + gain n s d d a i 0 (b i) =
      ∑ y ∈ range d, rest n d i * gain n s d d a i 0 y := by
  have hc : b i ≡ pack d d (b i) 0 [MOD low n d i] := by
    rw [h.full i hi]
    exact (pack_left h.privatePart.dpos (dvd_refl _) _ _).symm
  have hh := account h.privatePart h.blank hi (dvd_of_eq (h.full _ hi).symm) hb hc ha
  simpa only [Nat.div_self h.privatePart.dpos,sum_range_one,rebate,ite_eq_left Nat.ModEq.rfl] using hh

def change (A : Finset I) (i j : I) := Function.update (number A) i (number A j)

theorem exchange (h : Single n s d A) (hi : i ∈ s) (j : I) :
    (clear n s (change A i j)).card + gain n s d d (number A) i 0 (number A j) =
    (clear n s (number A)).card + gain n s d d (number A) i 0 (number A i) := by
  have he : change A i j i = number A j := Function.update_self _ _ _
  have hx : change A i j i < d := he.trans_lt (small h j)
  have hc := single_sum h hi hx (a:=number A)
    (fun k hk => Function.update_of_ne (mem_erase.mp hk).1 _ _)
  rw [he] at hc
  exact hc.trans (single_sum h hi (small h i) (fun _ _ => rfl)).symm

theorem letter_eq (h : Single n s d A) (hi : i ∈ s) {t : ℕ} (ht : t < d) :
    letter n d (number A) (pack d d t 0) i =
      if t = number A i then rest n d i - 1 else rest n d i := by
  rw [letter,h.full i hi]
  have hx := pack_left h.privatePart.dpos (dvd_refl d) t 0
  exact if_congr ⟨fun hm => (hx.symm.trans hm).eq_of_lt_of_lt ht (small h i),
    fun he => he ▸ hx⟩ rfl rfl

end
end Frontier.Anchor
