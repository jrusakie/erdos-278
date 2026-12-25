import Frontier.Scale.Primes
import Mathlib.Data.Fintype.EquivFin

/-! One pool for the coordinates, two pools for private factors. -/
namespace Frontier.Scale
open Finset
open scoped Classical
noncomputable section
variable {k t m r : ℕ} {D : Finset ℕ}
structure Pool (k : ℕ) (D : Finset ℕ) : Prop where
  size : D.card = width k
  prime : ∀ q ∈ D, Nat.Prime q
  lower : ∀ q ∈ D, width k < q
  upper : ∀ q ∈ D, q ≤ 16 * level k

theorem pool (hk : 8 ≤ k) : ∃ D, Pool k D := by
  obtain ⟨n,hn,hh⟩ := enough hk
  let T := Barrier.primes n \ range (width k + 1)
  have ht : width k ≤ T.card := by
    refine le_trans ?_ (le_card_sdiff _ _)
    rw [card_range]
    omega
  obtain ⟨D,hd,he⟩ := exists_subset_card_eq ht
  have hh (q) (hq : q ∈ D) := mem_filter.mp (mem_sdiff.mp (hd hq)).1
  refine ⟨D,he,fun q hq => (hh _ hq).2,?_,fun q hq =>
    (mem_range_succ_iff.mp (hh q hq).1).trans hn⟩
  intro q hq
  exact Nat.le_of_not_gt (fun hm => (mem_sdiff.mp (hd hq)).2 (mem_range.mpr hm))

structure Supply {I : Type*} (k : ℕ) (r : I → ℕ) : Prop where
  prime : ∀ i, Nat.Prime (r i)
  lower : ∀ i, 2^k < r i
  upper : ∀ i, r i ≤ 2^(2*k)
  unique : Function.Injective r

theorem supply {I : Type*} [Fintype I] (hk : 8 ≤ k) (hc : Fintype.card I ≤ 2^k) :
    ∃ r : I → ℕ, Supply k r := by
  obtain ⟨D,h⟩ := pool hk
  have hw : Fintype.card I ≤ D.card := hc.trans_eq h.size.symm
  obtain ⟨f,hg⟩ := Function.Embedding.exists_of_card_le_finset hw
  have hf (i) : f i ∈ D := hg ⟨i,rfl⟩
  exact ⟨f,fun i => h.prime _ (hf i),fun i => h.lower _ (hf i),
    fun i => (h.upper _ (hf i)).trans (width_le hk),f.injective⟩

end
end Frontier.Scale
