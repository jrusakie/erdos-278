import Frontier.Packing.Primes
import Frontier.Forcing.Interval

/-! Reserve one collection of multiplicative intervals for corrections.
Use the divergent reciprocal sum of the other colour for preparation. -/
namespace Frontier.Reserve
open Finset Real
open scoped Classical
noncomputable section

def Plenty (R : ℕ → Prop) :=
  ∀ k : ℕ, ∀ B : ℝ, ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ k < p ∧ R p) ∧ B < Packing.rate s

def shade (p : ℕ) := Nat.log 8 (p-1) % 2

def Bands (R : ℕ → Prop) :=
  ∀ x : ℝ, 1 ≤ x → ∃ t : ℝ, x ≤ t ∧ t ≤ 64*x ∧
    ∀ p : ℕ, t < p → (p:ℝ) ≤ 8*t → ¬ R p

structure Pool (R : ℕ → Prop) : Prop where
  start : Plenty R
  saved : Bands R

theorem band (a : ℕ) : Bands (fun p => shade p = a) := by
  intro x hx
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt x (show (1:ℝ) < 8 by norm_num)
  have he : ∃ k : ℕ, x < (8:ℝ)^k := ⟨_,hn⟩
  let k := Nat.find he
  have hp : x < (8:ℝ)^k := Nat.find_spec he
  have hu : (8:ℝ)^k ≤ 8*x := by
    have hk : 0 < k := Nat.pos_of_ne_zero (fun hh => by rw [hh,pow_zero] at hp; linarith)
    have h := le_of_not_gt (Nat.find_min he (show k-1 < k by omega))
    rw [show (8:ℝ)^k = 8*8^(k-1) from by rw [← pow_succ',Nat.sub_add_cancel hk]]
    linarith
  obtain ⟨j,hj,hj'⟩ : ∃ j : ℕ, (j = k ∨ j = k+1) ∧ j%2 ≠ a := by
    by_cases h : k%2 = a
    · exact ⟨k+1,.inr rfl,by omega⟩
    exact ⟨k,.inl rfl,h⟩
  refine ⟨8^j,?_,?_,?_⟩
  · rcases hj with rfl|rfl <;> first | linarith | rw [pow_succ]; linarith
  · rcases hj with rfl|rfl <;> first | linarith | rw [pow_succ]; linarith
  intro p hl hb
  have hi : 8^j < p := by exact_mod_cast hl
  have hh : p ≤ 8^(j+1) := by rw [pow_succ']; exact_mod_cast hb
  change shade p ≠ a
  rw [shade,Nat.log_eq_of_pow_le_of_lt_pow (by omega : 8^j ≤ p-1)
    (by omega : p-1 < 8^(j+1))]
  exact hj'

theorem pool : ∃ R, Pool R := by
  suffices Plenty (fun p => shade p = 0) ∨ Plenty (fun p => shade p = 1) by
    rcases this with h|h
    · exact ⟨_,h,band 0⟩
    exact ⟨_,h,band 1⟩
  by_contra! h
  obtain ⟨h₀,h₁⟩ := h
  unfold Plenty at h₀ h₁
  push Not at h₀ h₁
  obtain ⟨k,a,ha⟩ := h₀
  obtain ⟨l,b,hb⟩ := h₁
  obtain ⟨s,hs,hh⟩ := Packing.plenty (k+l) (a+b)
  have he : Packing.rate s = Packing.rate (s.filter fun p => shade p = 0)
      + Packing.rate (s.filter fun p => shade p = 1) := by
    have ht : s.filter (fun p => shade p = 1) = s.filter (fun p => ¬shade p = 0) := by
      apply Finset.ext
      intro p
      rw [mem_filter,mem_filter]
      have h : shade p = 1 ↔ ¬shade p = 0 := by unfold shade; omega
      exact and_congr_right (fun _ => h)
    rw [ht,Packing.rate,Packing.rate,Packing.rate,sum_filter_add_sum_filter_not]
  rw [he] at hh
  refine hh.not_ge (add_le_add (ha _ ?_) (hb _ ?_)) <;>
    intro p hp <;> obtain ⟨hs',hh'⟩ := mem_filter.mp hp <;>
    obtain ⟨hp',hl⟩ := hs p hs' <;> exact ⟨hp',by omega,hh'⟩

end
end Frontier.Reserve
