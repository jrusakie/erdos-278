import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

/-! A greedy construction of separated subset sums. The later
application only needs to separate partitions up to exchange of sides. -/
namespace Frontier.Barrier
open Finset

def weight (R p : ℕ) := 2*R - p
def score (R : ℕ) (s : Finset ℕ) := ∑ p ∈ s, weight R p
def apart (K a b : ℕ) := K+a ≤ b ∨ K+b ≤ a
def Separated (R K : ℕ) (s : Finset ℕ) :=
  ∀ a ⊆ s, ∀ b ⊆ s, a ≠ b → apart K (score R a) (score R b)

def bad (R K : ℕ) (s : Finset ℕ) :=
  (s.powerset ×ˢ s.powerset ×ˢ range (2*K+1)).image fun t =>
    2*R + score R t.1 + K - (score R t.2.1 + t.2.2)

variable {R K p : ℕ} {a b s : Finset ℕ}

theorem enough (s : Finset ℕ) :
    (bad R K s).card ≤ 4^s.card * (2*K+1) := by
  apply card_image_le.trans
  rw [card_product,card_product,card_powerset,card_range,← Nat.mul_assoc,
    ← Nat.mul_pow]

theorem fresh (hp : p ≤ 2*R) (hn : p ∉ bad R K s) : p ∉ s := by
  intro hi
  apply hn
  refine mem_image.mpr ⟨(∅,{p},K),mem_product.mpr ⟨mem_powerset.mpr (empty_subset _),
    mem_product.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hi),mem_range.mpr (by change K < 2*K+1; omega)⟩⟩,?_⟩
  simp only [score,sum_empty,sum_singleton,weight]
  omega

theorem separate (hp : p ≤ 2*R) (hn : p ∉ bad R K s) (ha : a ⊆ s) (hb : b ⊆ s) :
    apart K (weight R p + score R a) (score R b) := by
  unfold apart weight
  by_contra! h
  apply hn
  let j := 2*R - p + score R a + K - score R b
  refine mem_image.mpr ⟨(a,b,j),mem_product.mpr ⟨mem_powerset.mpr ha,
    mem_product.mpr ⟨mem_powerset.mpr hb,mem_range.mpr ?_⟩⟩,?_⟩
  · dsimp only [j]
    omega
  · dsimp only [j]
    omega

theorem extend (hp : p ≤ 2*R) (hn : p ∉ bad R K s) (h : Separated R K s) :
    Separated R K (insert p s) := by
  have he (t : Finset ℕ) (ht : t ⊆ insert p s) :
      t.erase p ⊆ s ∧ score R t = (if p ∈ t then weight R p else 0) + score R (t.erase p) := by
    refine ⟨fun i hi => (mem_insert.mp (ht (mem_of_mem_erase hi))).resolve_left (ne_of_mem_erase hi),?_⟩
    by_cases hm : p ∈ t
    · rw [ite_eq_left hm,score,score,add_sum_erase _ _ hm]
    · rw [ite_eq_right hm,erase_eq_of_notMem hm,zero_add]
  intro a ha b hb hab
  obtain ⟨ha',ea⟩ := he a ha
  obtain ⟨hb',eb⟩ := he b hb
  rw [ea,eb]
  by_cases hx : p ∈ a <;> by_cases hy : p ∈ b <;> simp only [hx,hy,↓reduceIte,Nat.zero_add]
  · have hh : a.erase p ≠ b.erase p :=
      fun h' => hab (by simpa only [insert_erase hx,insert_erase hy] using congrArg (insert p) h')
    have := h _ ha' _ hb' hh
    unfold apart at *
    omega
  · exact separate hp hn ha' hb'
  · exact Or.symm (separate hp hn hb' ha')
  · rw [erase_eq_of_notMem hx] at ha' ⊢
    rw [erase_eq_of_notMem hy] at hb' ⊢
    exact h _ ha' _ hb' hab

theorem choose_spaced {pool : Finset ℕ} (h : ∀ p ∈ pool, p ≤ 2*R)
    (m : ℕ) (hm : 4^m * (2*K+1) < pool.card) :
    ∃ s ⊆ pool, s.card = m ∧ Separated R K s := by
  induction m with
  | zero =>
    refine ⟨∅,empty_subset _,card_empty,?_⟩
    intro a ha b hb hne
    exact (hne ((subset_empty.mp ha).trans (subset_empty.mp hb).symm)).elim
  | succ m ih =>
    have hl : 4^m * (2*K+1) < pool.card :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ m))) hm
    obtain ⟨s,hs,hc,he⟩ := ih hl
    have hh := enough (R := R) (K := K) s
    rw [hc] at hh
    obtain ⟨p,hp,hn⟩ := exists_mem_notMem_of_card_lt_card (hh.trans_lt hl)
    exact ⟨insert p s,insert_subset hp hs,(card_insert_of_notMem (fresh (h p hp) hn)).trans
      (congrArg (· + 1) hc),extend (h p hp) hn he⟩

end Frontier.Barrier
