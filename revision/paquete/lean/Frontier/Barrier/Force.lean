import Frontier.Barrier.Split
import Frontier.Barrier.Rows

namespace Frontier.Barrier
open Finset Real
noncomputable section

variable {m R h q : ℕ} {s a b : Finset ℕ}

theorem part_pos (hi : Independent s) (a : Finset ℕ) : 0 < (part s a:ℝ) := by
  apply Nat.cast_pos.mpr
  apply prod_pos
  intro p hp
  have := hi.large p hp
  split <;> omega

theorem product (s a : Finset ℕ) :
    part s a * part s (s \ a) = ∏ p ∈ s, p*(p-1) := by
  rw [part,part,← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  by_cases ha : p ∈ a <;> simp [hp,ha,Nat.mul_comm]

theorem log_part (hi : Independent s) (a : Finset ℕ) :
    log (part s a:ℝ) =
    ∑ p ∈ s, log ((↑(if p ∈ a then p-1 else p):ℝ)) := by
  rw [part,Nat.cast_prod]
  apply Real.log_prod
  intro p hp
  have := hi.large _ hp
  exact Nat.cast_ne_zero.mpr (by split <;> omega)

theorem ratio (hi : Independent s) (ha : a ⊆ s) (R : ℕ) :
    (R:ℝ)^2*(log (part s (s \ a):ℝ) - log (part s a:ℝ)) = logGap R s a := by
  rw [log_part hi,log_part hi,← sum_sub_distrib,mul_sum,logGap]
  have h₀ : a = s.filter (· ∈ a) := by ext; simp; exact fun h => ha h
  have h₁ : s \ a = s.filter (· ∉ a) := by ext; simp
  conv_rhs => lhs; rw [h₀,sum_filter]
  conv_rhs => rhs; rw [h₁,sum_filter]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  have h := hi.large p hp
  have h' : (1:ℝ) < p := by exact_mod_cast h
  rw [step,Real.log_div (by linarith) (by linarith)]
  by_cases hm : p ∈ a <;> simp [hp,hm,Nat.cast_sub (le_of_lt h)]; ring

theorem shift (hq : q ∉ s) (ha : a ⊆ s) (R : ℕ) :
    logGap R (insert q s) a = logGap R s a - step R q := by
  have h : q ∉ a := fun e => hq (ha e)
  have he : insert q s \ a = insert q (s \ a) := by
    ext x
    by_cases hx : x=q <;> simp [hx,h]
  rw [logGap,logGap,he,sum_insert (by simp [hq])]
  ring

theorem objective (hi : Independent (insert q s)) (hq : q ∉ s)
    (ha : a ⊆ s) (hb : b ⊆ s) (R : ℕ)
    (hl : |logGap R s a - step R q| < |logGap R s b - step R q|) :
    total (insert q s) a < total (insert q s) b := by
  rw [← shift hq ha,← shift hq hb,
    ← ratio hi (ha.trans (subset_insert _ _)),← ratio hi (hb.trans (subset_insert _ _)),
    abs_mul,abs_mul] at hl
  have ht := lt_of_mul_lt_mul_left hl (abs_nonneg _)
  have he : part (insert q s) a * part (insert q s) (insert q s \ a) =
      part (insert q s) b * part (insert q s) (insert q s \ b) :=
    (product _ _).trans (product _ _).symm
  rw [abs_sub_comm,abs_sub_comm (log (part (insert q s) (insert q s \ b):ℝ))] at ht
  have hr := compare (part_pos hi a) (part_pos hi (insert q s \ a))
    (part_pos hi b) (part_pos hi (insert q s \ b)) (by exact_mod_cast he) ht
  unfold total
  exact_mod_cast hr

theorem clean (hc : Cluster m R s) (ht : Target m R h q s) :
    Independent (insert q s) ∧ q ∉ s := by
  have hq := ht.big
  constructor
  · constructor
    · intro p hp
      rcases mem_insert.mp hp with rfl|hp
      · omega
      · exact (hc.short _ hp).1.one_lt
    · intro p hp r hr hne
      rcases mem_insert.mp hp with rfl|hpa <;> rcases mem_insert.mp hr with rfl|hra
      · exact (hne rfl).elim
      · exact (ht.fresh _ hra).symm
      · exact ht.fresh _ hpa
      · exact (Nat.coprime_primes (hc.short _ hpa).1 (hc.short _ hra).1).mpr hne
  · intro hm
    have hh := (ht.fresh _ hm).gcd_eq_one
    rw [Nat.gcd_self] at hh
    omega

/-- After orienting a partition by its score, an actual new row forces
this exact side opposite the new mark, in every optimum. -/
theorem forces (hc : Cluster m R s) (ha : a ⊆ s)
    (ht : Target m R h q s) (hle : h ≤ m*R) (he : skew R s a = h)
    (x : ℕ → ℕ) (hne : a ≠ side s q x) :
    (clear row (insert q s) (assignment a)).card < (clear row (insert q s) x).card := by
  obtain ⟨hi,hq⟩ := clean hc ht
  have hb : side s q x ⊆ s := filter_subset _ _
  rw [cost hi,cost hi,assign hq ha]
  exact objective hi hq ha hb R (strict hc ha hb ht hle he hne)

end
end Frontier.Barrier
