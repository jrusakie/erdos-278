import Frontier.Paths.Box

/-! A feasible positive pattern has the same number of solutions
at all feasible pins. Translate by the difference of two witnesses. -/
namespace Frontier.Paths
open Finset Peel Conflict
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c x y : I → ℕ} {S T U V W : Finset I}
variable {E F H K : Edges I} {i j k u v : I} {d e f : ℕ}
variable {z l m : Box n}

def translate (hn : ∀ i, 0 < n i) (l m z : Box n) :=
  clip hn (fun i => val z i + val m i + (n i - val l i))

theorem balance (hn : ∀ i, 0 < n i) (l m z : Box n) (i : I) :
    val (translate hn l m z) i + val l i ≡ val z i + val m i [MOD n i] := by
  apply ((clip_mod hn (fun i => val z i + val m i + (n i - val l i)) i).add_right _).trans
  rw [Nat.add_assoc,Nat.sub_add_cancel (show val l i ≤ n i from (l i).isLt.le),Nat.add_modulus_modEq_iff]

theorem injective (hn : ∀ i, 0 < n i) (l m : Box n) : Function.Injective (translate hn l m) := by
  intro z w hh
  funext i
  have he := balance hn l m z i
  rw [hh] at he
  apply Fin.ext
  exact (Nat.ModEq.add_right_cancel' _ (he.symm.trans (balance hn l m w i))).eq_of_lt_of_lt
    (z i).isLt (w i).isLt

variable [Fintype I]

theorem carry (hn : ∀ i, 0 < n i) (hl : l ∈ solutions n S a F ∅)
    (hm : m ∈ solutions n S b F ∅) (hz : z ∈ solutions n S a F ∅) :
    translate hn l m z ∈ solutions n S b F ∅ := by
  obtain ⟨hl,hl'⟩ := mem_positive.mp hl
  obtain ⟨hm,hm'⟩ := mem_positive.mp hm
  obtain ⟨hz,hz'⟩ := mem_positive.mp hz
  apply mem_positive.mpr
  constructor
  · intro i hi
    have hu := (hz i hi).trans (hl i hi).symm
    have hv := (balance hn l m z i).trans (hu.add (hm i hi))
    rw [add_comm (val l i) (b i)] at hv
    exact Nat.ModEq.add_right_cancel' _ hv
  rintro ⟨i,j⟩ he
  have h₁ := (mem_graph _ _ _ _).mp (hl' he)
  have h₂ := (mem_graph _ _ _ _).mp (hm' he)
  have h₃ := (mem_graph _ _ _ _).mp (hz' he)
  have hi := (balance hn l m z i).of_dvd (Nat.gcd_dvd_left _ (n j))
  have hj := (balance hn l m z j).of_dvd (Nat.gcd_dvd_right (n i) _)
  exact (mem_graph _ _ _ _).mpr (h₁.add_right_cancel (hi.trans ((h₃.add h₂).trans hj.symm)))

theorem card_pos_eq (hn : ∀ i, 0 < n i)
    (h : (solutions n S a F ∅).Nonempty ↔ (solutions n S b F ∅).Nonempty) :
    (solutions n S a F ∅).card = (solutions n S b F ∅).card := by
  by_cases ha : (solutions n S a F ∅).Nonempty
  · obtain ⟨m,hm⟩ := h.mp ha
    obtain ⟨l,hl⟩ := ha
    exact le_antisymm
      (card_le_card_of_injOn (translate hn l m) (fun _ hz => carry hn hl hm hz) (injective hn _ _).injOn)
      (card_le_card_of_injOn (translate hn m l) (fun _ hz => carry hn hm hl hz) (injective hn _ _).injOn)
  rw [not_nonempty_iff_eq_empty.mp ha,not_nonempty_iff_eq_empty.mp (mt h.mpr ha)]

end
end Frontier.Paths
