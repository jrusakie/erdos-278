import Frontier.Range.Inject

/-! Initial word weights depend only on the short rows. Transport
their distinguishing property to an input with different long rows. -/
namespace Frontier.Range
open Finset Abundant Anchor Orbit
open scoped Classical
noncomputable section

variable {I : Type*} {n u a : I → ℕ} {s H : Finset I} {d r e : ℕ} {D W : Finset ℕ}

theorem size_profile (hp : Private n s d) (h : Shape n s d D H) (ha : Full n (s \ H) d D a)
    (hs : ∀ i ∈ s \ H, rest n d i ≤ 2^e) (hr : s.card = r) :
    ∀ x < d, profile n (s \ H) d a x ≤ 2^(e*r) := by
  intro x hx
  rw [Orbit.factors (short_private hp h ha) _ hx]
  calc
    _ ≤ ∏ _i ∈ s \ H, 2^e := by
      apply prod_le_prod
      intro i hi
      split
      · exact (Nat.sub_le _ _).trans (hs _ hi)
      exact hs _ hi
    _ ≤ _ := by
      rw [prod_const,← pow_mul]
      exact Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left _ ((card_le_card sdiff_subset).trans_eq hr))

theorem update_full (ha : Full n s d D a) (he : ∀ i ∈ s, u i = n i) :
    Full u s d D a := by
  have ht (q) : group u s d q = group n s d q := by
    apply filter_congr
    intro i hi
    rw [Anchor.low,Anchor.low,he i hi]
  constructor
  · intro q hq
    rw [ht]
    exact ha.size q hq
  intro q hq
  rw [ht]
  exact ha.rigid q hq

theorem transfer (hp : Private n s d) (h : Shape n s d D H) (ha : Full n (s \ H) d D a)
    (hu : Private u s d) (hh : Shape u s d D H) (he : ∀ i ∈ s \ H, u i = n i)
    (hw : W ⊆ range d)
    (hf : ∀ i ∈ H, ∀ x ∈ W, ∀ y ∈ W,
      profile n (s \ H) d a x ≡ profile n (s \ H) d a y [MOD rest u d i] → x=y) :
    W.card.descFactorial H.card ≤ (values u s).card := by
  have ha' := update_full ha he
  have hs (x) (hx : x ∈ W) : profile u (s \ H) d a x = profile n (s \ H) d a x := by
    have hl := mem_range.mp (hw hx)
    rw [Orbit.factors (short_private hu hh ha') _ hl,Orbit.factors (short_private hp h ha) _ hl]
    apply prod_congr rfl
    intro i hi
    simp only [rest,he i hi]
  apply many hu hh ha' hw
  intro i hi x hx y hy
  rw [hs x hx,hs y hy]
  exact hf i hi x hx y hy

end
end Frontier.Range
