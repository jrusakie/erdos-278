import Frontier.Peel.Dominate
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.PrimeCounting

/-! No large prime factor has to be found. Padding all the columns
to a common depth avoids testing shapes during the reconstruction. -/
namespace Frontier.Peel
open Finset
open scoped Classical
noncomputable section

def stages (T k p : ℕ) :=
  if p ≤ T then [Stage.block p k] else List.replicate k (Stage.digit p)

def schedule (T r k : ℕ) := r.primesLE.toList.flatMap (stages T k)

variable {T r p k : ℕ}

theorem planned (T r k : ℕ) : PlanOk T r (schedule T r k) := by
  intro c hc
  obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hc
  obtain ⟨hl,hh⟩ := Nat.mem_primesLE.mp (mem_toList.mp hp)
  rw [stages] at hm
  split at hm
  · rw [List.mem_singleton.mp hm]
    exact hh
  next h =>
    rw [(List.mem_replicate.mp hm).2]
    exact ⟨hh,lt_of_not_ge h,hl⟩

theorem batch_weight (T k p : ℕ) : weight (stages T k p) = p^k := by
  by_cases h : p ≤ T
  · simp [weight,stages,h,radix]
  · simp [weight,stages,h,List.map_replicate,List.prod_replicate,radix]

theorem contains (T k : ℕ) (hp : p.Prime) (hl : p ≤ r) :
    p^k ∣ weight (schedule T r k) := by
  have hh : p ∈ r.primesLE.toList := mem_toList.mpr (Nat.mem_primesLE.mpr ⟨hl,hp⟩)
  obtain ⟨s,t,he⟩ := List.append_of_mem hh
  rw [schedule,he,List.flatMap_append,List.flatMap_cons]
  unfold weight
  rw [List.map_append,List.prod_append,List.map_append,List.prod_append,← batch_weight T k p]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem batch_fuel (T r k p : ℕ) :
    fuel r (stages T k p) = if p ≤ T then 2*r else 0 := by
  by_cases h : p ≤ T
  · simp [fuel,stages,h,slots]
  · simp [fuel,stages,h,List.map_replicate,List.sum_replicate,slots]

theorem flat_fuel (T r k : ℕ) (l : List ℕ) (hl : l.Nodup) :
    fuel r (l.flatMap (stages T k)) =
    ∑ p ∈ l.toFinset, if p ≤ T then 2*r else 0 := by
  induction l with
  | nil => simp [fuel]
  | cons p l ih =>
    obtain ⟨hp,hl⟩ := List.nodup_cons.mp hl
    have hh (s t : List Stage) : fuel r (s ++ t) = fuel r s + fuel r t := by
      simp [fuel]
    rw [List.flatMap_cons,hh,batch_fuel,ih hl,List.toFinset_cons,
      sum_insert (by simpa using hp)]

theorem fuel_bound (T r k : ℕ) :
    fuel r (schedule T r k) ≤ T.primesLE.card * (2*r) := by
  rw [schedule,flat_fuel _ _ _ _ (nodup_toList _),toList_toFinset,← sum_filter,
    sum_const,smul_eq_mul]
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro p hp
  obtain ⟨hm,hl⟩ := mem_filter.mp hp
  exact Nat.mem_primesLE.mpr ⟨hl,(Nat.mem_primesLE.mp hm).2⟩

variable {I : Type*} [Fintype I] {n : I → ℕ}

def height (n : I → ℕ) := Nat.log 2 (period n) + 1

theorem stripped (hn : ∀ i, 0 < n i) (T r : ℕ) :
    Rough r (rest n (weight (schedule T r (height n)))) := by
  intro i p hp hl h
  have hw := weight_pos (planned T r (height n))
  have hs := hp.factorization_pos_of_dvd (residual_pos (hn i) _).ne' h
  rw [residual_val (hn i) hw] at hs
  have hc := (hp.pow_dvd_iff_le_factorization hw.ne').mp (contains T (height n) hp hl)
  have he : height n < (n i).factorization p := by omega
  have hd := (hp.pow_dvd_iff_le_factorization (hn i).ne').mpr he.le
  have ht := Nat.pow_le_pow_left hp.two_le (height n)
  have hh : p^height n ≤ period n :=
    Nat.le_of_dvd (span_pos hn _) (hd.trans (dvd_lcm (mem_univ i)))
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (period n)).not_ge (ht.trans hh)

end
end Frontier.Peel
