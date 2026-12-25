import Frontier.Peel.Shortest
import Frontier.Scale.Separation

/-! The worst exponent is sharp for lists chosen before the samples,
even if each sample has just two rows. On these very inputs the lone
full-family objective has the direct answer Abundant.answer. -/
namespace Frontier.Peel
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {n : I → ℕ} {C : List (I → ℕ)}

theorem contains_values (hn : ∀ i, 0 < n i) (h : Pairwise n C) :
    Abundant.values n univ ⊆ C.toFinset.image (fun a => (clear n univ a).card) := by
  intro k hk
  obtain ⟨a,hs,rfl⟩ := (mem_filter.mp hk).2
  obtain ⟨b,hb,he⟩ := necessary hn h a
  exact mem_image.mpr ⟨b,List.mem_toFinset.mpr hb,
    le_antisymm (Compact.monotone hn he) (Compact.monotone hn (hs b he))⟩

theorem each_value (hn : ∀ i, 0 < n i) (h : Pairwise n C) :
    (Abundant.densities n).card ≤ C.length := by
  rw [Abundant.number_densities hn]
  exact (card_le_card (contains_values hn h)).trans
    (card_image_le.trans (List.toFinset_card_le _))

theorem density_bound (hn : ∀ i, 0 < n i) :
    (Abundant.densities n).card ≤ (basis n).card ∧
    (basis n).card ≤ 2^capBits (Fintype.card I) := by
  rw [← minimum_size]
  have h := shortest hn
  exact ⟨each_value hn (pairs h.1),h.2.2.1.trans h.2.2.2⟩

variable {r : ℕ}

theorem bit_lower {I : Type} [Fintype I] {n : I → ℕ} {C : List (I → ℕ)}
    (h : Scale.Example r n) (hc : Pairwise n C) :
    2^Scale.bits n ≤ C.length^80 :=
  h.values.trans (Nat.pow_le_pow_left (each_value h.pos hc) _)

theorem row_lower {I : Type} [Fintype I] {n : I → ℕ} {C : List (I → ℕ)}
    (h : Scale.Example r n) (hc : Pairwise n C) {B : ℕ} (hB : C.length ≤ 2^B) :
    r^3 * Nat.log 2 r ≤ 102400 * B^2 := by
  have hh := (bit_lower h hc).trans (Nat.pow_le_pow_left hB 80)
  rw [← pow_mul] at hh
  have he : Scale.bits n ≤ B*80 := by
    by_contra! h
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) h).not_ge hh
  exact h.low.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 2)).trans_eq (by ring))

theorem sharp (hr : 16777216 ≤ r) :
    ∃ (I : Type) (inst : Fintype I) (n : I → ℕ), @Scale.Example I inst r n ∧
      Universal n (menu n) ∧ (menu n).length ≤ 2^capBits r ∧
      (∀ C, Pairwise n C → 2^Scale.bits n ≤ C.length^80) ∧
      (∀ C, Pairwise n C → ∀ B : ℕ, C.length ≤ 2^B → r^3 * Nat.log 2 r ≤ 102400 * B^2) := by
  obtain ⟨I,inst,n,h⟩ := Scale.separation hr
  have hm := shortest h.pos
  refine ⟨I,inst,n,h,hm.1,?_,fun _ => bit_lower h,fun _ hc _ => row_lower h hc⟩
  have hle := hm.2.2.1.trans hm.2.2.2
  rwa [h.size] at hle

end
end Frontier.Peel
