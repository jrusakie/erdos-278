import Frontier.Range.Collision
import Mathlib.Tactic.Ring

/-! A single prime bundle and a single set of at least half the
words work at once, independently of the long row being decoded. -/
namespace Frontier.Range
open Finset
open scoped Classical
noncomputable section

variable {B J : Type*} [Fintype B] {p : B × J → ℕ} {u v h d x : ℕ} {F : ℕ → ℕ}

def trouble (p : B × J → ℕ) (F : ℕ → ℕ) (d x : ℕ) :=
  ((range d).erase x).biUnion fun y => ties p (F x) (F y)

def loss (p : B × J → ℕ) (F : ℕ → ℕ) (d : ℕ) (b : B) :=
  (range d).filter fun x => b ∈ trouble p F d x

theorem bad_bundles (hp : ∀ i, (p i).Prime) (hu : Function.Injective p)
    (hi : Set.InjOn F (range d : Finset ℕ)) (hf : ∀ x < d, F x ≤ 2^h) (hx : x < d) :
    (trouble p F d x).card ≤ d*h := by
  apply card_biUnion_le.trans
  have hh (y) (hy : y ∈ (range d).erase x) : (ties p (F x) (F y)).card ≤ h := by
    obtain ⟨hl,ht⟩ := mem_erase.mp hy
    exact ties_bound hp hu (fun he => hl (hi ht (mem_range.mpr hx) he.symm))
      (hf x hx) (hf y (mem_range.mp ht))
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((card_le_card (erase_subset _ _)).trans_eq (card_range _))

theorem total_loss (hp : ∀ i, (p i).Prime) (hu : Function.Injective p)
    (hi : Set.InjOn F (range d : Finset ℕ)) (hf : ∀ x < d, F x ≤ 2^h) :
    ∑ b, (loss p F d b).card ≤ d*(d*h) := by
  calc
    _ = ∑ x ∈ range d, (trouble p F d x).card := by
      unfold loss
      simp only [card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [← card_filter]
      congr 1
      ext
      simp
    _ ≤ ∑ _ ∈ range d, (d*h) := sum_le_sum fun _ hx =>
      bad_bundles hp hu hi hf (mem_range.mp hx)
    _ = d*(d*h) := by rw [sum_const,card_range,smul_eq_mul]

theorem bundle (hp : ∀ i, (p i).Prime) (hu : Function.Injective p)
    (hi : Set.InjOn F (range d : Finset ℕ)) (hf : ∀ x < d, F x ≤ 2^h)
    (hb : 0 < Fintype.card B) (ht : 2 * (d*h) ≤ Fintype.card B) :
    ∃ b, ∃ W ⊆ range d, d ≤ 2*W.card ∧
      ∀ x ∈ W, ∀ y ∈ W, ∀ j, F x ≡ F y [MOD p (b,j)] → x=y := by
  have hne : (univ : Finset B).Nonempty := card_pos.mp (by rwa [card_univ])
  obtain ⟨b,_,hm⟩ := exists_min_image univ (fun j => (loss p F d j).card) hne
  have he := (sum_le_sum hm).trans (total_loss hp hu hi hf)
  rw [sum_const,card_univ,smul_eq_mul] at he
  have hc : 2*(loss p F d b).card ≤ d := by
    apply Nat.le_of_mul_le_mul_left _ hb
    calc
      _ = 2*(Fintype.card B * (loss p F d b).card) := by ring
      _ ≤ 2*(d*(d*h)) := Nat.mul_le_mul_left 2 he
      _ = 2*(d*h)*d := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ht
  let W := range d \ loss p F d b
  have ha : W.card + (loss p F d b).card = d :=
    (card_sdiff_add_card_eq_card (filter_subset _ _)).trans (card_range _)
  refine ⟨b,W,sdiff_subset,by omega,?_⟩
  intro x hx y hy j h
  by_contra hn
  obtain ⟨hx',hg⟩ := mem_sdiff.mp hx
  exact hg (mem_filter.mpr ⟨hx',mem_biUnion.mpr
    ⟨y,mem_erase.mpr ⟨Ne.symm hn,(mem_sdiff.mp hy).1⟩,mem_filter.mpr ⟨mem_univ _,j,h⟩⟩⟩)

end
end Frontier.Range
