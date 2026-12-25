import Frontier.Abundant.Order
import Frontier.Abundant.Together

/-! A class recognisable from the input. All witnesses and
arithmetic in the rule depend only on the moduli. -/
namespace Frontier.Abundant
open Finset Orbit Anchor
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
variable {H : Finset I} {D : Finset ℕ} {M : ℕ}
structure Recognized (n : I → ℕ) (s : Finset I) : Prop where
  privatePart : Private n s (shared n s)
  groups : Groups n s (longRows n s) (shared n s) (columns n s)
  frame : Frame n s (shared n s) (columns n s) (strong n s (longRows n s) (shared n s))

theorem recognize (hp : Private n s d) (h : Groups n s H d D)
    (hh : 1 < H.card) (hw : 1 < D.card)
    (hs : ∀ i ∈ s \ H, rest n d i ≤ M)
    (hl : ∀ k ∈ H, H.card * M^2 < rest n d k) : Recognized n s := by
  obtain ⟨hd,hH,hD⟩ := read_off hp h hh hw
  constructor <;> simp only [hd,hH,hD]
  · exact hp
  · exact h
  exact Abundant.frame hp h hs hl

theorem ranked (hp : Private n s d) (hf : Frame n s d D (strong n s H d)) :
    Optimal n s (assign n s H d D) := by
  apply (classify hp hf _).1.mpr
  intro q hq i _ hi j hj hn he
  have hb := hf.blocks _ hq
  rw [assigned hf hq hi,assigned hf hq (by rw [hb.single _ hj])] at he
  exact label_ne hp hb.subset hj hn (he.eq_of_lt_of_lt (label_lt hb _ _) (label_lt hb _ _))

theorem same_value (hp : Private n s d) (h : Groups n s H d D)
    (hf : Frame n s d D (strong n s H d)) :
    formula n s H d D (assign n s H d D) = result n s H d D (strong n s H d) := by
  have ha : ∀ i ∈ H, assign n s H d D i = 0 := by
    intro i hi
    rw [assign]
    split
    · exact ite_eq_right (fun hs => (mem_sdiff.mp (smaller hs).1).2 hi)
    rfl
  have ho : ∀ q ∈ D, Disjoint (strong n s H d q) H := fun q _ => nonlong q
  rw [← Anchor.value hp h.shape ha,← (closed hp hf h.shape ho).1]
  exact Nat.le_antisymm (ranked hp hf _) (Anchor.winner hp hf _)

end
end Frontier.Abundant
