import Frontier.Layer.Parity

/-! Exact minima for the inactive pair and the active triple. -/
namespace Frontier.Layer
open Finset Barrier
variable {p q r m : ℕ}

theorem penalty_lower (hpq : p < q) (r x y z : ℕ) :
    min p r ≤ penalty p q r x y z := by
  unfold penalty
  split_ifs <;> omega

def marks (p q r : ℕ) (i : ℕ) :=
  if i = p then 0 else if i = q then (if p ≤ r then 1 else 0) else 1

theorem penalty_min (hpq : p < q) (h₂ : p ≠ r) (h₃ : q ≠ r) :
    penalty p q r (marks p q r p%2) (marks p q r q%2) (marks p q r r%2) = min p r := by
  by_cases h : p ≤ r
  · simp [penalty,marks,ne_of_gt hpq,h₂.symm,h₃.symm,h]
  · simp [penalty,marks,ne_of_gt hpq,h₂.symm,h₃.symm,h,min_eq_right (not_le.mp h).le]

def value (p q r : ℕ) := r * baseline p q + min p r - p*q

theorem triple (h : Independent {p,q,r}) (hpq : p < q) (h₂ : p ≠ r) (h₃ : q ≠ r) :
    MinimumHoles row {p,q,r} (value p q r) ∧
    (clear row {p,q,r} (marks p q r)).card + p*q = r * baseline p q + min p r := by
  have he := equation h hpq.ne h₂ h₃ (marks p q r)
  rw [penalty_min hpq h₂ h₃] at he
  refine ⟨⟨?_,marks p q r,?_⟩,he⟩
  · intro a
    have := equation h hpq.ne h₂ h₃ a
    have := penalty_lower hpq r (a p%2) (a q%2) (a r%2)
    unfold value
    omega
  · unfold value
    omega

theorem pair_formula (h : Independent {p,q}) (hpq : p < q) (a : ℕ → ℕ) :
    (clear row {p,q} a).card = baseline p q + if a p % 2 = a q % 2 then 1 else 0 := by
  rw [clear_size,profile_total (by decide : 0 < 2),sum_range_succ,sum_range_succ,
    sum_range_zero,Nat.zero_add,factors h (by simp) _ (by decide : 0 < 2),
    factors h (by simp) _ (by decide : 1 < 2)]
  simp only [prod_insert (show p ∉ ({q} : Finset ℕ) by simp [hpq.ne]),prod_singleton]
  have hp := h.large p (by simp)
  have hq := h.large q (by simp)
  have hx : a p%2 = 0 ∨ a p%2 = 1 := by omega
  have hy : a q%2 = 0 ∨ a q%2 = 1 := by omega
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show p ≠ 0 by omega)
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show q ≠ 0 by omega)
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> simp [hx,hy,baseline] <;> ring

theorem pair (h : Independent {p,q}) (hpq : p < q) : MinimumHoles row {p,q} (baseline p q) := by
  refine ⟨fun a => (Nat.le_add_right _ _).trans_eq (pair_formula h hpq a).symm,fun i => if i=p then 0 else 1,?_⟩
  rw [pair_formula h hpq]
  simp [ne_of_gt hpq]

end Frontier.Layer
