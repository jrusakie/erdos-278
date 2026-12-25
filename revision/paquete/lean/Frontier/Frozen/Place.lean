import Frontier.Frozen.Shape

/-! Explicit witness at two prescribed zero positions. -/
namespace Frontier.Frozen.Four
open Finset
open scoped Classical
noncomputable section

def c (i : ℕ) := if i = 48 then 11 else if i = 16 ∨ i = 24 then 1 else 0
def b (x y i : ℕ) := if i = 4 then x else y
def marks (x y : ℕ) := Cut.labels Family.size rows 4 (b x y) c

theorem cover : ∀ z ∈ range 12, ∃ i ∈ others, z ≡ c i [MOD high i] := by decide +kernel

theorem zero {x y z : ℕ} (h : z = x ∨ z = y) (hz : z < 4) :
    V (marks x y) z = 0 := by
  rw [V,marks,Cut.cell Family.positive divisor _ _ hz,Cut.gap,card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hl,hh⟩ := mem_filter.mp ht
  rcases h with rfl|rfl
  · have hi : 4 ∈ S (b z y) z :=
      mem_filter.mpr ⟨by decide,by rw [b,ite_eq_left rfl]⟩
    exact hh 4 hi (by rw [show rest Family.size 4 4 = 1 by decide]; exact Nat.modEq_one)
  change t ∈ range (spanOf high rows) at hl
  rw [show spanOf high rows = 12 by decide +kernel] at hl
  obtain ⟨i,hi,he⟩ := cover t hl
  have hn : i ≠ 4 := fun h => (by decide : 4 ∉ others) (h ▸ hi)
  have hi' : i ∈ S (b x z) z :=
    mem_filter.mpr ⟨(by decide : others ⊆ rows) hi,by rw [b,ite_eq_right hn]⟩
  exact hh i hi' he

def target := V (marks 0 1)
def other := V (marks 1 3)

theorem display :
    target 0 = 0 ∧ target 1 = 0 ∧ target 2 = 12 ∧ target 3 = 12 ∧
    other 0 = 12 ∧ other 1 = 0 ∧ other 2 = 12 ∧ other 3 = 0 := by
  have h₀ : target 0 = 0 := zero (.inl rfl) (by decide)
  have h₁ : target 1 = 0 := zero (.inr rfl) (by decide)
  have h₂ : other 1 = 0 := zero (.inl rfl) (by decide)
  have h₃ : other 3 = 0 := zero (.inr rfl) (by decide)
  have h₄ {z} := shape (z := z) (by decide) (by decide) (by decide) h₀ h₁
  have h₅ {z} := shape (z := z) (by decide) (by decide) (by decide) h₂ h₃
  exact ⟨h₀,h₁,h₄ (by decide) (by decide) (by decide),h₄ (by decide) (by decide) (by decide),
    h₅ (by decide) (by decide) (by decide),h₂,h₅ (by decide) (by decide) (by decide),h₃⟩

end
end Frontier.Frozen.Four
