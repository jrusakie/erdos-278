import Frontier.Selector.Occupation
import Frontier.Selector.Upper

/-! On each occupied selector letter count a disjoint rectangle of
survivors. The same decoded ink is used throughout the count. -/
namespace Frontier.Grid.Scheme
open Finset
open scoped Classical
noncomputable section

variable (F : Scheme)

def extracted (a : F.Label) : Ink :=
  fun j => if hj : j ∈ F.V then a.ink (F.tip ⟨j,hj⟩) else 0

def choices (D : F.Sets) (a : F.Label) (s : ℕ) (t i : F.Idx) :=
  if i = t then F.opened D a s t else F.cold D a s i

def rectangle (D : F.Sets) (a : F.Label) (s : ℕ) (t : F.Idx) :=
  Fintype.piFinset (F.cells {s} (F.choices D a s t) (F.guarded D a t))

variable {F} {D : F.Sets} {a : F.Label} {t : F.Idx} {s y A : ℕ} {z : F.Word}

theorem rectangle_safe (hs : s ∈ D F.S) (hm : Miss (F.T t.val) (F.extracted a) y)
    (hz : z ∈ F.rectangle D a s t) : z ∈ F.board.kept D a y := by
  obtain ⟨hz,hx,hb⟩ := (F.mem_cells _).mp hz
  have hz' := mem_singleton.mp hz
  have ho (i : F.Idx) : z (F.X i) ∈ F.opened D a s i := by
    by_cases h : i = t
    · subst i
      simpa [choices] using hx t
    · have h' := hx i
      rw [choices,ite_eq_right h] at h'
      exact (mem_cold h').1
  rw [Board.kept,mem_filter,F.safe]
  constructor
  · apply Fintype.mem_piFinset.mpr
    rintro (⟨⟩|i|⟨j,c⟩)
    · exact hz'.symm ▸ hs
    · exact (mem_opened (ho i)).1
    · have he := hb j c
      unfold guarded at he
      split at he
      · exact (mem_sdiff.mp he).1
      · exact (mem_erase.mp he).2
  · refine ⟨?_,?_,?_⟩
    · intro i l hi
      exact (mem_opened (ho i)).2 l (hz'.symm.trans hi)
    · intro i j l hi he
      by_cases h : i = t
      · subst i
        have h' := hb j (F.link t j)
        rw [guarded,ite_eq_left rfl] at h'
        exact (mem_sdiff.mp h').2 (mem_image.mpr ⟨l,mem_univ _,he.symm⟩)
      · have h' := hx i
        rw [choices,ite_eq_right h] at h'
        exact (mem_cold h').2 j l hi
    · intro j hy
      have hh : true ≠ F.link t j := by
        intro hl
        have hj : j.val ∈ F.T t.val := of_decide_eq_true hl.symm
        exact hm j.val hj (by simpa only [extracted,dite_eq_left j.property] using hy)
      have h' := hb j true
      rw [guarded,ite_eq_right hh] at h'
      exact (mem_erase.mp h').1

theorem rectangle_card (h : F.Scale A) (hD : ∀ i, (D i).card = F.sizes i)
    {σ : F.Idx → ℕ} (hi : Function.Injective σ) (hσ : ∀ i, F.Heavy a A (σ i) i)
    (t : F.Idx) :
    F.factor (3*A*F.r) F.r ≤ (F.rectangle D a (σ t) t).card := by
  rw [rectangle,F.product,card_singleton,one_mul,factor]
  apply Nat.mul_le_mul
  · rw [← F.one_fixed t]
    apply prod_le_prod
    intro i _
    by_cases he : i = t
    · subst i
      rw [choices,ite_eq_left rfl,ite_eq_left rfl]
      exact enough_opened ((Nat.zero_le _).trans_lt h.large) hD a _ _
    · rw [choices,ite_eq_right he,ite_eq_right he]
      exact other_cold h hD (hσ i) (hi.ne he)
  · have he : (∏ _j : F.Key, F.r) = F.r ^ F.V.card := by simp [Key]
    rw [← he]
    apply prod_le_prod
    intro j _
    apply le_trans _ (Nat.mul_le_mul (enough_guarded hD a t j true)
      (enough_guarded hD a t j false))
    cases F.link t j <;> simp

theorem lower (h : F.Scale A) (hD : ∀ i, (D i).card = F.sizes i)
    {d : ℕ} {u : Vector} (hcost : F.board.cost d u D a < A^F.m) :
    F.factor (3*A*F.r) F.r * invoice d u (F.extracted a) F.m F.T ≤
      F.board.cost d u D a := by
  rw [F.sum_tests, mul_sum]
  apply sum_le_sum
  intro y hy
  by_cases hu : u y = 0
  · simp [hu]
  obtain ⟨σ,hi,hσ⟩ := occupied h hD (mem_range.mp hy) (Nat.pos_of_ne_zero hu) hcost
  let W := fun t : F.Idx =>
    if Miss (F.T t.val) (F.extracted a) y then F.rectangle D a (σ t) t else ∅
  have hs : univ.biUnion W ⊆ F.board.kept D a y := by
    intro z hz
    obtain ⟨t,_,ht⟩ := mem_biUnion.mp hz
    unfold W at ht
    split at ht
    · next hm => exact rectangle_safe (hσ t).1 hm ht
    · exact (notMem_empty _ ht).elim
  have hd : (↑(univ : Finset F.Idx) : Set F.Idx).PairwiseDisjoint W := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro z h₁ h₂
    have hz (t : F.Idx) (ht : z ∈ W t) : z F.S = σ t := by
      unfold W at ht
      split at ht
      · exact mem_singleton.mp ((F.mem_cells _).mp ht).1
      · exact (notMem_empty _ ht).elim
    exact hij (hi ((hz i h₁).symm.trans (hz j h₂)))
  apply le_trans _ (Nat.mul_le_mul_left _ (card_le_card hs))
  rw [card_biUnion hd,mul_sum,mul_sum]
  apply sum_le_sum
  intro t _
  unfold W
  split
  · rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (rectangle_card h hD hi (fun i => (hσ i).2) t)
  · simp

end
end Frontier.Grid.Scheme
