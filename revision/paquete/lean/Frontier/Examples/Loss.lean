import Frontier.Examples.Marks

/-! Sorting the coordinates loses information even if all the remaining
rows are reoptimized. Both four-coordinate vectors have multiset
{0,1,2,2}, but the best completions have 12 and 10 holes. -/
namespace Frontier.Parity
open Finset Points

def completion (b : ℕ) : ℕ → ℕ
  | 6 => 1
  | 8 => b
  | 12 => if b = 1 then 2 else 5
  | 18 => 5
  | _ => 0

def stats (b : ℕ) : List ℕ :=
  (List.range 4).map (fun i => (fibre (binary (completion b)) 4 i).card)

theorem indistinguishable_sorted :
    stats 1 = [0,1,2,2] ∧ stats 2 = [0,2,1,2] := by decide +kernel

theorem balanced_parity (a : ℕ → ℕ) (h₄ : a 4 = 0) (h₈ : a 8 = 1) (z : ℕ) :
    (fibre (binary a) 2 z).card ≤ 3 := by
  have he : fibre (binary a) 2 z = fibre (binary (completion 1)) 2 (z % 2) := by
    unfold binary fibre
    rw [h₄,h₈,Nat.mod_mod]
    rfl
  rw [he]
  have h := Nat.mod_lt z (by decide : 0 < 2)
  rcases (show z%2 = 0 ∨ z%2 = 1 by omega) with hz|hz <;> rw [hz] <;> decide +kernel

theorem balanced_bound (a : ℕ → ℕ) (h₄ : a 4 = 0) (h₈ : a 8 = 1) :
    12 ≤ (finalA a).card := by
  let G := twoRows (binary a) (a 3)
  let W := remove G 6 (a 6)
  have ⟨hv,h₅⟩ := binary_size a
  have hg : G ⊆ range 24 := Subset.trans (sub_remove _ _ _) (inside _ _ _)
  have hw : W ⊆ G := sub_remove _ _ _
  have hu : early a ⊆ G := Subset.trans (sub_remove _ _ _) hw
  have bound (z : ℕ) : (fibre G 6 z).card ≤ 3 :=
    (twoRows_le hv _ _).trans (balanced_parity a h₄ h₈ z)
  have h₀ : G.card = 2*(binary a).card := twoRows_size hv _
  have h₆ : (fibre G 6 (a 6)).card + W.card = G.card := accounting _ _ _
  have h₁₂ : (fibre W 12 (a 12)).card + (early a).card = W.card := accounting _ _ _
  have h₂ : (fibre W 12 (a 12)).card ≤ 2 :=
    capacity (Subset.trans hw hg) (by decide) (by decide) _
  have h₃ := bound (a 6)
  have he : (expand (early a) 24 72).card = 3*(early a).card :=
    expand_card (early_range a) (by decide)
  have hi : (fibre (expand (early a) 24 72) 18 (a 18)).card = (fibre (early a) 6 (a 18)).card :=
    intercept (early_range a) (by decide) (by decide) (by decide) _
  have hr := accounting (expand (early a) 24 72) 18 (a 18)
  have hc := (fibre_mono hu 6 (a 18)).trans (bound _)
  unfold finalA
  omega

theorem different_even_after_reoptimization :
    (finalA (completion 1)).card = 12 ∧
    (∀ a, a 4 = 0 → a 8 = 1 → 12 ≤ (finalA a).card) ∧
    (finalA (completion 2)).card = 10 ∧
    (∀ a, a 4 = 0 → a 8 = 2 → 10 ≤ (finalA a).card) :=
  ⟨by decide +kernel,balanced_bound,by decide +kernel,fun a _ _ => at_least_ten a⟩

end Frontier.Parity
