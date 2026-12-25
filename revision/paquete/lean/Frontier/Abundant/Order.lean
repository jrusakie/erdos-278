import Frontier.Abundant.ReadOff

/-! Give explicit ranks to the rows in an anchor set, breaking
no ties since private factors are distinct. -/
namespace Frontier.Abundant
open Finset Orbit Anchor
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
variable {H : Finset I} {D : Finset ℕ} {M : ℕ}
def below (r : I → ℕ) (A : Finset I) (i : I) := A.filter fun j => r j < r i
def label (r : I → ℕ) (A : Finset I) (i : I) :=
  if i ∈ A then (below r A i).card + 1 else 0

theorem label_lt (h : Block n s d q A) (r : I → ℕ) (i : I) : label r A i < q := by
  by_cases hi : i ∈ A
  · have hh : below r A i ⊂ A := by
      refine ⟨filter_subset _ _,fun h' => ?_⟩
      exact (lt_irrefl (r i)) (mem_filter.mp (h' hi)).2
    rw [label,ite_eq_left hi]
    exact (Nat.succ_le_of_lt (card_lt_card hh)).trans_lt h.spare
  rw [label,ite_eq_right hi]
  exact Nat.zero_lt_of_lt h.large

theorem label_order (hi : i ∈ A) (hj : j ∈ A) (hh : r i < r j) :
    label r A i < label r A j := by
  have hs : below r A i ⊂ below r A j := by
    refine ⟨?_,fun h => ?_⟩
    · intro k hk
      obtain ⟨hk',ht⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨hk',ht.trans hh⟩
    exact (lt_irrefl (r i)) (mem_filter.mp (h (mem_filter.mpr ⟨hi,hh⟩))).2
  rw [label,label,ite_eq_left hi,ite_eq_left hj]
  exact Nat.succ_lt_succ (card_lt_card hs)

theorem label_ne (hp : Private n s d) (hs : A ⊆ s) (hj : j ∈ A) (hne : i ≠ j) :
    label (rest n d) A i ≠ label (rest n d) A j := by
  by_cases hi : i ∈ A
  · have hn := hp.inj.ne (hs hi) (hs hj) hne
    rcases lt_or_gt_of_ne hn with hl|hl
    · exact (label_order hi hj hl).ne
    exact (label_order hj hi hl).ne'
  rw [label,label,ite_eq_right hi,ite_eq_left hj]
  exact Nat.zero_ne_add_one _

def assign (n : I → ℕ) (s H : Finset I) (d : ℕ) (D : Finset ℕ) (i : I) :=
  if Anchor.low n d i ∈ D then label (rest n d) (strong n s H d (Anchor.low n d i)) i else 0

theorem assigned (hf : Frame n s d D (strong n s H d)) (hq : q ∈ D)
    (hi : q ∣ Anchor.low n d i) :
    assign n s H d D i = label (rest n d) (strong n s H d q) i := by
  by_cases hm : Anchor.low n d i ∈ D
  · rw [assign,ite_eq_left hm,← hf.apart _ hq _ hm hi]
  have hn : i ∉ strong n s H d q := fun hx => hm (((hf.blocks _ hq).single _ hx).symm ▸ hq)
  rw [assign,ite_eq_right hm,label,ite_eq_right hn]

end
end Frontier.Abundant
