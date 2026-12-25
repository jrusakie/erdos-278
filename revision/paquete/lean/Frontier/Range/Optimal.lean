import Frontier.Range.Gap
import Frontier.Range.Orbit
import Frontier.Peel.Sharp

/-! The leading 1/2 is sharp, already on minimal graphs of distinct
squarefree inputs with a direct formula for the optimum. The same
lower estimate applies to every fixed list for the pair tests. -/
namespace Frontier.Range
open Finset Filter CongruenceCovering Scale Abundant
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {n : I → ℕ} {δ : ℝ} {r : ℕ}

theorem mem_minimal (hn : ∀ i, 0 < n i) :
    δ ∈ Abundant.densities n ↔ ∃ a : I → ℕ, Abundant.Minimal n univ a ∧
      HasNatDensity {x : ℕ | Covered n (fun i => (a i : ℤ)) x} δ := by
  refine ⟨attained_minimal hn,?_⟩
  rintro ⟨a,hs,ha⟩
  have hh := Compact.total_area n univ a
  have he := Compact.count_volume hn a
  rw [Compact.measure hn] at he
  refine mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),a,hs,rfl⟩,?_⟩
  · exact (card_le_card (filter_subset _ _)).trans_eq (card_range _)
  rw [← tendsto_nhds_unique (limits hn _) ha,coveredValue,dens,
    show Frontier.period n - (clear n univ a).card = count n (fun i => (a i : ℤ)) by
      unfold Frontier.period; omega]

structure Saturated (r : ℕ) (n : I → ℕ) : Prop where
  size : Fintype.card I = r
  pos : ∀ i, 0 < n i
  distinct : Function.Injective n
  squarefree : ∀ i, Squarefree (n i)
  low : r^3 * Nat.log 2 r ≤ 1024 * bits n^2
  high : bits n^2 ≤ r^3 * Nat.log 2 r
  values : 2^bits n ≤ (Abundant.densities n).card^2 * 2^(9*r*Nat.log 2 r)
  ratio : ∀ t : ℕ, (34*t+2)^4 ≤ r → (2^bits n)^t ≤ (Abundant.densities n).card^(2*t+1)
  subset : (Abundant.densities n).card ≤ (Range.densities n).card
  ceiling : (Range.densities n).card^2 ≤ ∏ i, n i
  binary : (∏ i, n i) ≤ 2^bits n
  basis : (Abundant.densities n).card ≤ (Peel.basis n).card
  lists : ∀ C, Peel.Pairwise n C → 2^bits n ≤ C.length^2 * 2^(9*r*Nat.log 2 r)
  rows : ∀ C, Peel.Pairwise n C → ∀ B : ℕ, C.length ≤ 2^B → r^3 * Nat.log 2 r ≤ 9216 * B^2
  recognized : Recognized n univ
  holes : Abundant.answer n < 1
  maximum : IsGreatest {δ : ℝ | ∃ b : I → ℤ, HasNatDensity {x : ℕ | Covered n b x} δ}
    (Abundant.answer n)
  witness : HasNatDensity {x : ℕ | Covered n (fun i => (Abundant.residues n i : ℤ)) x}
    (Abundant.answer n)
  small : ∀ i, Abundant.residues n i < n i
  equality : ∀ b : I → ℤ, HasNatDensity {x : ℕ | Covered n b x} (Abundant.answer n) ↔
    optimalGraph n (reduce n b)

theorem rows (hn : ∀ i, 0 < n i) (hl : r^3 * Nat.log 2 r ≤ 1024 * bits n^2)
    (hv : 2^bits n ≤ (Abundant.densities n).card^3)
    {C : List (I → ℕ)} (hc : Peel.Pairwise n C) {B : ℕ} (hB : C.length ≤ 2^B) :
    r^3 * Nat.log 2 r ≤ 9216 * B^2 := by
  have hh := hv.trans (Nat.pow_le_pow_left ((Peel.each_value hn hc).trans hB) _)
  rw [← pow_mul] at hh
  have ht : bits n ≤ B*3 := Nat.le_of_not_gt (fun hm =>
    (Nat.pow_lt_pow_right (by decide : 1 < 2) hm).not_ge hh)
  exact hl.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2)).trans_eq (by ring))

theorem optimal (hr : 16777216 ≤ r) :
    ∃ (I : Type) (inst : Fintype I) (n : I → ℕ), @Saturated I inst r n := by
  obtain ⟨k,D,m,p,h⟩ := construct hr
  obtain ⟨u,hu,hv⟩ := retain h
  have hp := hu.privatePart.pos
  have hv' := hu.ratio hv 1 (by omega)
  rw [pow_one] at hv'
  obtain ⟨hl,hh⟩ := hu.lengths
  obtain ⟨hs,hc,hb⟩ := ceiling hp
  obtain ⟨hm,ha,ht,he⟩ := Abundant.correct hu.recognized
  refine ⟨Rows D m,inferInstance,moduli u,hu.card,hp,hu.inj,hu.free,hl,hh,hu.close hv,
    hu.ratio hv,hs,hc,hb,(Peel.density_bound hp).1,?_,fun _ hC _ => rows hp hl hv' hC,
    hu.recognized,no_cover hu.recognized,hm,ha,ht,he⟩
  intro C hC
  exact (hu.close hv).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Peel.each_value hp hC) 2))

end
end Frontier.Range
