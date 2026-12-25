import Frontier.Compact.Evaluate

/-! A diagnostic for the Boolean cube, where some clique polynomials have
no interpretation as attainable coverage. -/
namespace Frontier.Masks
open Finset

def rows : Finset ℕ := {6,10,15,30}
def group : Finset ℕ := {6,10}
def cycle (i j : ℕ) := decide (i = j ∨ (i ∈ group ↔ j ∉ group))
def enlarged (i j : ℕ) := cycle i j || decide (i ∈ group ∧ j ∈ group)

def expression (F : ℕ → ℕ → Bool) : ℤ :=
  ∑ t ∈ rows.powerset.filter (·.Nonempty), (-1:ℤ)^(t.card+1) *
    (if ∀ i ∈ t, ∀ j ∈ t, F i j = true then (30 / spanOf id t : ℕ) else 0)

def Actual (F : ℕ → ℕ → Bool) :=
  ∃ a : ℕ → ℕ, ∀ i ∈ rows, ∀ j ∈ rows, F i j = true ↔ a i ≡ a j [MOD i.gcd j]

theorem counterexample :
    (∀ i ∈ rows, ∀ j ∈ rows, cycle i j = true → enlarged i j = true) ∧
    expression cycle = 7 ∧ expression enlarged = 8 ∧
    expression (fun _ _ => true) = 8 ∧
    Compact.volume id rows (fun _ => 0) = 8 := by decide +kernel

theorem impossible : ¬ Actual cycle := by
  rintro ⟨a,h⟩
  have h₃ : a 15 ≡ a 30 [MOD 3] :=
    (show a 15 ≡ a 6 [MOD 3] from (h 15 (by decide) 6 (by decide)).mp (by decide)).trans
      (((h 6 (by decide) 30 (by decide)).mp (by decide)).of_dvd (by decide))
  have h₅ : a 15 ≡ a 30 [MOD 5] :=
    (show a 15 ≡ a 10 [MOD 5] from (h 15 (by decide) 10 (by decide)).mp (by decide)).trans
      (((h 10 (by decide) 30 (by decide)).mp (by decide)).of_dvd (by decide))
  have hm : a 15 ≡ a 30 [MOD (15:ℕ).gcd 30] := by
    change a 15 ≡ a 30 [MOD 3 * 5]
    exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 3 5)).mp ⟨h₃,h₅⟩
  exact (by decide : cycle 15 30 ≠ true) ((h 15 (by decide) 30 (by decide)).mpr hm)

end Frontier.Masks
