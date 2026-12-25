import Frontier.Bags.Sound

/-! Any faithful decomposition computes the same greatest
density and actual reduced residues. -/
namespace Frontier.Bags
open Finset Sieve
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c : I → ℕ} {S A B U V : Finset I}
variable {F K : Finset (Finset I)} {i j : I} {d r p q t h w : ℕ}
open Frontier.Bags.Tree
variable {T L R : Tree I} {G : Peel.Edges I}
variable [Fintype I]
open Filter CongruenceCovering

def Ready (n : I → ℕ) (T : Tree I) := Valid T ∧ terms T = cells (net n)

def volume (n : I → ℕ) (T : Tree I) :=
  (chosen n (2*width T) (depthBound (Fintype.card I) (width T)) T).2.toNat

def density (n : I → ℕ) (T : Tree I) := (volume n T : ℝ) / period n

def output (n : I → ℕ) (T : Tree I) :=
  Sieve.lift n (labels n (2*width T) (depthBound (Fintype.card I) (width T)) T)

theorem covered (hn : ∀ i, 0 < n i) (ht : Ready n T) :
    count n (fun i => (output n T i : ℤ)) = volume n T := by
  have hh := attained ht.1 (enough hn ht.1 ht.2)
  rw [ht.2,counted hn] at hh
  exact (Int.toNat_natCast _).symm.trans (congrArg Int.toNat hh)

theorem bound (hn : ∀ i, 0 < n i) (ht : Ready n T) (a : I → ℤ) :
    count n a ≤ volume n T := by
  have hh := (maximal ht.1 (enough hn ht.1 ht.2) (reduce n a)).2
  rw [ht.2] at hh
  exact (Int.toNat_natCast _).ge.trans (Int.toNat_le_toNat ((upper hn a).trans hh))

theorem witness (hn : ∀ i, 0 < n i) (ht : Ready n T) :
    (∀ i, output n T i < n i) ∧
    HasNatDensity {x : ℕ | Covered n (fun i => (output n T i : ℤ)) x} (density n T) := by
  refine ⟨small_lift hn _,?_⟩
  rw [density,← covered hn ht]
  exact limits hn _

theorem greatest (hn : ∀ i, 0 < n i) (ht : Ready n T) :
    IsGreatest {δ : ℝ | ∃ a : I → ℤ, HasNatDensity {x : ℕ | Covered n a x} δ} (density n T) := by
  refine ⟨⟨_,(witness hn ht).2⟩,?_⟩
  rintro δ ⟨a,ha⟩
  rw [← tendsto_nhds_unique (limits hn a) ha]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (bound hn ht a)) (Nat.cast_nonneg _)

end
end Frontier.Bags
