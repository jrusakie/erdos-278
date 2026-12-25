import Frontier.Anchor.Classify

/-! Assign nonzero letters to the anchors and zero everywhere else.
Any numbering inside a block gives the same answer. -/
namespace Frontier.Anchor
open Finset Orbit
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
variable {D : Finset ℕ} {G : ℕ → Finset I}
def number (A : Finset I) (i : I) :=
  if hi : i ∈ A then ((Fintype.equivFin ↥A) ⟨i,hi⟩).val+1 else 0

def place (n : I → ℕ) (d : ℕ) (D : Finset ℕ) (G : ℕ → Finset I) (i : I) :=
  if low n d i ∈ D then number (G (low n d i)) i else 0

theorem at_digit (h : Frame n s d D G) (hq : q ∈ D) (hi : q ∣ low n d i) :
    place n d D G i = number (G q) i := by
  by_cases hm : low n d i ∈ D
  · rw [place,ite_eq_left hm,← h.apart _ hq _ hm hi]
  have hn : i ∉ G q := fun hx => hm (((h.blocks _ hq).single _ hx).symm ▸ hq)
  rw [place,ite_eq_right hm,number,dite_eq_right hn]

theorem number_lt (h : Block n s d q A) (i : I) : number A i < q := by
  by_cases hi : i ∈ A
  · rw [number,dite_eq_left hi]
    have hh := ((Fintype.equivFin ↥A) ⟨i,hi⟩).isLt
    exact (Nat.succ_le_of_lt (hh.trans_eq (Fintype.card_coe _))).trans_lt h.spare
  rw [number,dite_eq_right hi]
  exact Nat.zero_lt_of_lt h.large

theorem different (hj : j ∈ A) (hn : i ≠ j) : number A i ≠ number A j := by
  rw [number,number,dite_eq_left hj]
  by_cases hi : i ∈ A
  · rw [dite_eq_left hi]
    intro he
    exact hn (congrArg Subtype.val ((Fintype.equivFin ↥A).injective (Fin.ext (Nat.succ.inj he))))
  rw [dite_eq_right hi]
  exact Nat.zero_ne_add_one _

theorem works (h : Frame n s d D G) : Arranged n s d D G (place n d D G) := by
  intro q hq i _ hi j hj hn he
  have hb := h.blocks q hq
  rw [at_digit h hq hi,at_digit h hq (by rw [hb.single _ hj])] at he
  exact different hj hn (he.eq_of_lt_of_lt (number_lt hb _) (number_lt hb _))

theorem winner (hp : Private n s d) (h : Frame n s d D G) :
    Optimal n s (place n d D G) := ((classify hp h _).1).mpr (works h)

end
end Frontier.Anchor
