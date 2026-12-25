import Frontier.Six.Density

/-! A comparison with maximum cut. Edges in both orientations,
no restrictions on triangles. Only parity affects the graph score. -/
namespace Frontier.Cuts
open Finset Six Compact Peel
open scoped Classical
noncomputable section

variable {r N B : ℕ} {F : Fin r → Fin r → Prop} {n a b : Fin r → ℕ}
variable {i j k : Fin r} {e : Fin r × Fin r}

def pending (F : Fin r → Fin r → Prop) (a : Fin r → ℕ) :=
  (univ : Finset (Fin r)).offDiag.filter fun e => F e.1 e.2 ∧ a e.1 % 2 = a e.2 % 2

def uncut (F : Fin r → Fin r → Prop) (a : Fin r → ℕ) := (pending F a).card

def paint (a : Fin r → ℕ) (i : Fin r) := 2*i.val + a i % 2

structure Model (F : Fin r → Fin r → Prop) (n : Fin r → ℕ) (N B : ℕ) : Prop where
  simple : Function.Injective n
  large : r*r*(2*B + 2*r) < N
  low : ∀ i, N ≤ n i
  high : ∀ i, n i ≤ N+B
  edge : ∀ i j, i ≠ j → F i j → (n i).gcd (n j) = 2
  skip : ∀ i j, i ≠ j → ¬ F i j → 2*r < (n i).gcd (n j)

theorem mem_pending :
    (i,j) ∈ pending F a ↔ i ≠ j ∧ F i j ∧ a i % 2 = a j % 2 := by simp [pending]

theorem uncut_le (F : Fin r → Fin r → Prop) (a : Fin r → ℕ) : uncut F a ≤ r*r := by
  refine le_trans (card_le_card (filter_subset _ _)) ?_
  rw [offDiag_card,card_univ,Fintype.card_fin]
  exact Nat.sub_le _ _

theorem Model.pos (h : Model F n N B) : 0 < N := Nat.zero_lt_of_lt h.large

theorem Model.live (h : Model F n N B) (i) : 0 < n i := h.pos.trans_le (h.low i)

theorem colour (a : Fin r → ℕ) (i) : paint a i % 2 = a i % 2 := by
  unfold paint
  omega

theorem Model.keep (h : Model F n N B) (he : i ≠ j) :
    Meets n (paint a) i j ↔ F i j ∧ a i % 2 = a j % 2 := by
  by_cases hg : F i j
  · rw [Meets,h.edge _ _ he hg,Nat.ModEq,colour,colour,and_iff_right hg]
  rw [iff_false_intro (not_and.mpr (fun k => (hg k).elim)),iff_false]
  intro hm
  have hh := h.skip i j he hg
  have h₁ : paint a i < 2*r := by unfold paint; omega
  have h₂ : paint a j < 2*r := by unfold paint; omega
  have hd := Nat.ModEq.eq_of_lt_of_lt hm (h₁.trans hh) (h₂.trans hh)
  apply he
  apply Fin.ext
  unfold paint at hd
  omega

theorem Model.divisor (h : Model F n N B) (he : i ≠ j) (hm : Meets n (paint a) i j) :
    (n i).gcd (n j) = 2 := h.edge i j he ((h.keep he).mp hm).1

theorem Model.improve (h : Model F n N B) (a : Fin r → ℕ) :
    fraction n a univ ≤ fraction n (paint a) univ := by
  have hu : Nested n univ (paint a) a := by
    intro i _ j _ hm
    by_cases he : i=j
    · subst j; exact Nat.ModEq.refl _
    rw [h.divisor he hm,Nat.ModEq]
    exact ((h.keep he).mp hm).2
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Compact.transfer h.live hu)) (by positivity)

end
end Frontier.Cuts
