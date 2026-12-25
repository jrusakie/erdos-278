import Frontier.Balance.Perm
import Frontier.Balance.Prepare

/-! The finite set of attainable close rivals, with no restriction
on their placements of the new rows. -/
namespace Frontier.Balance
open Finset
open scoped Classical
noncomputable section
open Reserve Real
variable {J : Type} [Fintype J] [Nonempty J] {C : Chart J} {R : ℕ → Prop} {k B : ℕ}
variable {X S T η : ℝ} {r z : J → ℝ} {s : Finset ℕ}
variable {A : Finset (J → ℕ)} {v : J → ℕ}

def labels (s : Finset ℕ) (b : ↥s → J) : ℕ → J :=
  fun p => if h : p ∈ s then b ⟨p,h⟩ else Classical.arbitrary _

def zone (A : Finset (J → ℕ)) (s : Finset ℕ) (K S : ℝ) (r : J → ℝ) :=
  ((A ×ˢ (univ : Finset (↥s → J))).image
    (fun p => raw s p.1 (labels s p.2))).filter (fun z => Near K S z ∧ ¬Permuted r z)

theorem mem_zone {K : ℝ} :
    z ∈ zone A s K S r ↔ Near K S z ∧ ¬Permuted r z ∧
      ∃ u ∈ A, ∃ b, raw s u b = z := by
  constructor
  · intro h
    obtain ⟨ha,hb,hc⟩ := mem_filter.mp h
    obtain ⟨⟨u,b⟩,hp,rfl⟩ := mem_image.mp ha
    exact ⟨hb,hc,u,(mem_product.mp hp).1,labels s b,rfl⟩
  rintro ⟨hb,hc,u,hu,b,rfl⟩
  exact mem_filter.mpr ⟨mem_image.mpr ⟨⟨u,fun p => b p⟩,mem_product.mpr ⟨hu,mem_univ _⟩,
    raw_congr u fun p hp => dite_eq_left hp⟩,hb,hc⟩

def Valid (C : Chart J) (R : ℕ → Prop) (k B : ℕ) (X : ℝ) (v : J → ℕ)
    (A : Finset (J → ℕ)) (S : ℝ) (r : J → ℝ) (Z : Finset (J → ℝ)) :=
  ∃ (s : Finset ℕ) (a : ℕ → J) (N : ℕ), r = raw s v a ∧ Z = zone A s C.K S r ∧
    0 < S ∧ X ≤ 1/S ∧ Shape C S r ∧ Paid J S N ∧ Loaded R k B N s

variable {Z : Finset (J → ℝ)}

theorem start (h : Room C R k η X) (hr : Plenty R) (hv : ∀ i, 0 < v i)
    (hb : 0 < B) (A : Finset (J → ℕ)) : ∃ S r Z, Valid C R k B X v A S r Z := by
  let W := max X B
  have hw : 4 ≤ W := h.base.trans (le_max_left _ _)
  have hp : 0 < W := by linarith
  let S := 1/W
  have hs : 0 < S := by unfold S; positivity
  have he : 1/S = W := one_div_one_div _
  have hx : X ≤ 1/S := he.symm ▸ (le_max_left _ _ : X ≤ W)
  obtain ⟨s,a,ha,hh⟩ := setup hr hv hs ((h.limit hs hx).trans h.small) k B univ
  have hl := prepare hb (s := s) (k := k) (R := R) (by
    intro p hp
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := ha p hp
    exact ⟨h₁,h₂,h₃,h₄⟩)
  refine ⟨S,raw s v a,zone A s C.K S (raw s v a),s,a,B,rfl,rfl,hs,hx,
    fun i => hh i (mem_univ _),?_,hl⟩
  unfold Paid
  rw [he]
  have hg := log_four.trans (log_le_log (by norm_num) hw)
  have hf : 1 ≤ factor J := le_add_of_nonneg_left (Nat.cast_nonneg _)
  apply (log_le_log (Nat.cast_pos.mpr hb) (le_max_right X B)).trans
  exact le_trans (by nlinarith : log W ≤ (log W)^2)
    (le_mul_of_one_le_left (sq_nonneg _) hf)

end
end Frontier.Balance
