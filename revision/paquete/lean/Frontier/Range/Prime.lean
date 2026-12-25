import Frontier.Range.Budget
import Frontier.Range.Bundle

/-! Enough disjoint prime bundles without using asymptotic prime counts. -/
namespace Frontier.Range
open Finset Scale
open scoped Classical
noncomputable section
variable {k m r : ℕ} {D : Finset ℕ}
variable {p g : Rows D m → ℕ}

abbrev Batches (D : Finset ℕ) (k : ℕ) := Fin (Scale.period D*2^(8*k))

structure Fresh (k : ℕ) (D : Finset ℕ) {J : Type*} (p : J → ℕ) : Prop where
  prime : ∀ i, Nat.Prime (p i)
  lower : ∀ i, Scale.period D < p i
  upper : ∀ i, p i ≤ 2^(ell D + 16*k)
  unique : Function.Injective p

theorem supply (h : Bracket r k) (hD : Pool k D) {I : Type*} [Fintype I] (hr : Fintype.card I = r) :
    ∃ P : Batches D k × I → ℕ, Fresh k D P := by
  let n := 2^(ell D + 16*k - 1)
  have hk := h.start
  have hn : 4 ≤ n := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2 ≤ ell D+16*k-1 by omega)
  have he : 2*n = 2^(ell D + 16*k) := by
    unfold n
    rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have hh : Scale.period D+Scale.period D*2^(8*k)*r < (Barrier.primes n).card :=
    Nat.lt_of_mul_lt_mul_left ((cost h hD).trans_lt (Barrier.many n _ hn he))
  let T := Barrier.primes n \ range (Scale.period D + 1)
  have ht : Fintype.card (Batches D k × I) ≤ T.card := by
    refine le_trans ?_ (le_card_sdiff _ _)
    rw [Fintype.card_prod,Fintype.card_fin,hr,card_range]
    omega
  obtain ⟨f,hg⟩ := Function.Embedding.exists_of_card_le_finset ht
  have hf (i) : f i ∈ T := hg ⟨i,rfl⟩
  have hx (i) := mem_filter.mp (mem_sdiff.mp (hf i)).1
  refine ⟨f,fun i => (hx i).2,?_,fun i => (mem_range_succ_iff.mp (hx i).1).trans_eq he,
    f.injective⟩
  intro i
  exact Nat.lt_of_not_ge (fun h => (mem_sdiff.mp (hf i)).2 (mem_range_succ_iff.mpr h))

theorem common_set (h : Bracket r k) (hD : Pool k D) {I : Type*} [Fintype I]
    (hr : Fintype.card I = r) {F : ℕ → ℕ}
    (hi : Set.InjOn F (range (Scale.period D) : Finset ℕ))
    (hf : ∀ x < Scale.period D, F x ≤ 2^(8*k*r)) :
    ∃ g : I → ℕ, Fresh k D g ∧ ∃ W ⊆ range (Scale.period D), Scale.period D ≤ 2*W.card ∧
      ∀ x ∈ W, ∀ y ∈ W, ∀ i, F x ≡ F y [MOD g i] → x=y := by
  obtain ⟨P,hP⟩ := Range.supply h hD hr
  have hb : 0 < Fintype.card (Batches D k) := by
    rw [Fintype.card_fin]
    exact Nat.mul_pos hD.positive (Nat.two_pow_pos _)
  have ht := batches h (Scale.period D)
  obtain ⟨b,hb⟩ := bundle hP.prime hP.unique hi hf hb (by rw [Fintype.card_fin]; exact ht)
  exact ⟨fun i => P (b,i),⟨fun i => hP.prime _,fun i => hP.lower _,fun i => hP.upper _,
    fun _ _ he => (Prod.mk.inj (hP.unique he)).2⟩,hb⟩

end
end Frontier.Range
