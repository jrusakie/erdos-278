import Frontier.Range.Structure
import Frontier.Range.Transfer

/-! Simultaneous construction and decoding after changing long rows. -/
namespace Frontier.Range
open Finset Scale
open scoped Classical
noncomputable section
variable {k m r : ℕ} {D : Finset ℕ}
variable {p g : Rows D m → ℕ}
open Anchor Abundant Orbit

theorem space (h : Refit r k D m p) {W : Finset ℕ}
    (hw : Scale.period D ≤ 2*W.card) : 2^(ell D-2) ≤ W.card+1-m := by
  have ht := long_level h.scale.start
  have hl := (limits_ell h.scale.start h.base).1
  have hs : m ≤ 2^(ell D-2) :=
    (((Nat.le_add_left _ _).trans_eq h.total).trans h.scale.capacity).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hd : 2^(ell D-2)*4 ≤ Scale.period D := by
    rw [show 4=2^2 by decide,← pow_add,Nat.sub_add_cancel (by omega)]
    exact Nat.pow_log_le_self _ h.base.positive.ne'
  omega

theorem retain (h : Design r k D m p) :
    ∃ u : Rows D m → ℕ, Refit r k D m u ∧
      2^((ell D-2)*m) ≤ (Abundant.densities (moduli u)).card := by
  have hp := h.privatePart
  have hh := h.groups
  have ha := Abundant.complete hp hh (frame hp hh h.large.short h.margin)
  have hc : (univ : Finset (Rows D m)).card = r := card_univ.trans h.card
  have hf := size_profile hp hh.shape ha h.large.short hc
  obtain ⟨g,hg,W,hw,ht,hx⟩ := common_set h.scale h.base h.card
    (fun _ hx _ hy => read_word hp hh.shape ha (mem_range.mp hx) (mem_range.mp hy)) hf
  have hr := refit h hg
  refine ⟨splice p g,hr,?_⟩
  rw [number_densities hr.privatePart.pos,pow_mul]
  refine (Nat.pow_le_pow_left (space hr ht) m).trans ((Nat.pow_sub_le_descFactorial _ _).trans ?_)
  conv_lhs => rw [← long_size D m]
  refine transfer hp hh.shape ha hr.privatePart hr.groups.shape ?_ hw ?_
  · intro i hi
    simp only [mem_sdiff] at hi
    rw [moduli,moduli,splice,ite_eq_right hi.2]
  intro i hi x he y hy
  rw [hr.high,splice,ite_eq_left hi]
  exact hx _ he _ hy i

end
end Frontier.Range
