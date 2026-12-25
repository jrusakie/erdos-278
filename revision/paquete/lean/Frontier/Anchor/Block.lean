import Frontier.Anchor.Spread

/-! The selected anchors use only one low coordinate. Other rows
may interact arbitrarily across the remaining coordinates. -/
namespace Frontier.Anchor
open Finset Orbit
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
def low (n : I → ℕ) (d : ℕ) (i : I) := (n i).gcd d
def letter (n : I → ℕ) (d : ℕ) (a : I → ℕ) (x : ℕ) (i : I) :=
  if x ≡ a i [MOD low n d i] then rest n d i - 1 else rest n d i

def others (n : I → ℕ) (s : Finset I) (d q : ℕ) (A : Finset I) :=
  s.filter (fun k => q ∣ low n d k ∧ k ∉ A)

structure Block (n : I → ℕ) (s : Finset I) (d q : ℕ) (A : Finset I) : Prop where
  large : 1 < q
  divides : q ∣ d
  slots : ∀ i ∈ s, q ∣ low n d i ∨ (low n d i).Coprime q
  subset : A ⊆ s
  single : ∀ j ∈ A, low n d j = q
  spare : A.card < q
  wins : ∀ j ∈ A, ∀ k ∈ others n s d q A,
    Spread (rest n d) ((others n s d q A).erase k) j (q - A.card)

def EmptyAt (A : Finset I) (a : I → ℕ) (q w : ℕ) :=
  w < q ∧ ∀ j ∈ A, ¬w ≡ a j [MOD q]

theorem outside (h : Block n s d q A) (a : I → ℕ) :
    ∃ w, EmptyAt A a q w := by
  let V := A.image (fun i => a i % q)
  have hc : V.card < (range q).card := card_image_le.trans_lt (by rw [card_range]; exact h.spare)
  obtain ⟨w,hw,hv⟩ := not_subset.mp (mt card_le_card hc.not_ge)
  have hw' := mem_range.mp hw
  refine ⟨w,hw',?_⟩
  intro j hj he
  exact hv (mem_image.mpr ⟨j,hj,Eq.trans he.symm (Nat.mod_eq_of_lt hw')⟩)

theorem at_anchor (hp : Private n s d) (h : Block n s d q A)
    (hj : j ∈ A) {u z : ℕ} (a : I → ℕ) :
    letter n d a (pack d q u z) j =
      if u ≡ a j [MOD q] then rest n d j - 1 else rest n d j := by
  unfold letter
  rw [h.single j hj]
  have hx := pack_left hp.dpos h.divides u z
  exact if_congr ⟨fun hm => hx.symm.trans hm,fun hm => hx.trans hm⟩ rfl rfl

theorem elsewhere (hp : Private n s d) (h : Block n s d q A)
    (hi : (low n d i).Coprime q) (u w z : ℕ) (a : I → ℕ) :
    letter n d a (pack d q u z) i = letter n d a (pack d q w z) i := by
  have he : pack d q u z ≡ pack d q w z [MOD low n d i] := by
    rw [pack_iff hp.dpos h.divides (show low n d i ∣ d from Nat.gcd_dvd_right _ _) u w z z,
      hi.gcd_eq_one]
    exact ⟨by simp [Nat.ModEq,Nat.mod_one],Nat.ModEq.rfl⟩
  exact if_congr ⟨fun hm => he.symm.trans hm,fun hm => he.trans hm⟩ rfl rfl

end
end Frontier.Anchor
