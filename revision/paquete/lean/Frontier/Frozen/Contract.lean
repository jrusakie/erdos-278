import Frontier.Frozen.Place

/-! A sufficient subfamily for freely reassigned exterior labels. -/
namespace Frontier.Frozen.Four
open Finset
open scoped Classical
noncomputable section

def good (v : Vector) := ∀ x < 4, ∀ y < 4, v x = 0 → v y = 0 → x ≡ y [MOD 2]
def keep := {a : Vector | good (V a)}
def menu := V '' keep

def collapse (x : ℕ) := (2*x)%4

theorem marked (x : ℕ) (hx : x < 4) :
    other x = if x%2 = 0 then 12 else 0 := by
  obtain ⟨_,_,_,_,h₀,h₁,h₂,h₃⟩ := display
  rcases (show x=0 ∨ x=1 ∨ x=2 ∨ x=3 by omega) with rfl|rfl|rfl|rfl
  · exact h₀
  · exact h₁
  · exact h₂
  exact h₃

theorem included : other ∈ menu := by
  refine ⟨marks 1 3,?_,rfl⟩
  intro x hx y hy hu hv
  change other x = 0 at hu
  change other y = 0 at hv
  rw [marked x hx] at hu
  rw [marked y hy] at hv
  rw [Nat.ModEq]
  split at hu <;> split at hv <;> omega

theorem simplify {a : Vector} (h : ¬good (V a)) : PriceLe 4 {other} (V a) := by
  unfold good at h
  push Not at h
  obtain ⟨x,hx,y,hy,h₀,h₁,he⟩ := h
  rw [Nat.ModEq] at he
  have hm (i : ℕ) : i ∈ live 4 (V a) ↔ i < 4 ∧ i ≠ x ∧ i ≠ y := by
    rw [live,mem_filter,mem_range]
    refine and_congr_right fun hi => ?_
    constructor
    · exact fun hz => ⟨fun h => hz (h.symm ▸ h₀),fun h => hz (h.symm ▸ h₁)⟩
    rintro ⟨hi₀,hi₁⟩
    rw [shape hx hy (by omega) h₀ h₁ hi hi₀.symm hi₁.symm]
    decide
  have ho (i : ℕ) : i ∈ live 4 other ↔ i < 4 ∧ i%2 = 0 := by
    rw [live,mem_filter,mem_range]
    refine and_congr_right fun hi => ?_
    rw [marked i hi]
    split <;> omega
  have hf (i : ℕ) : collapse i < 4 ∧ collapse i % 2 = 0 := by unfold collapse; omega
  apply Relabel.suffices_one (f := collapse)
  · refine ⟨⟨fun i _ => (ho (collapse i)).mpr (hf i),?_,?_⟩,?_⟩
    · intro i hi j hj hh
      obtain ⟨h₂,h₃,h₄⟩ := (hm i).mp hi
      obtain ⟨h₅,h₆,h₇⟩ := (hm j).mp hj
      unfold collapse at hh
      omega
    · intro i hi
      obtain ⟨hl,hh⟩ := (ho i).mp hi
      have hc : ∀ x ∈ range 4, ∀ y ∈ range 4, x%2 ≠ y%2 →
          ∀ i ∈ range 4, i%2 = 0 → ∃ z ∈ range 4, z ≠ x ∧ z ≠ y ∧ collapse z = i :=
        by decide +kernel
      obtain ⟨z,hz,h₃,h₄,h₅⟩ := hc x (mem_range.mpr hx) y (mem_range.mpr hy) he i (mem_range.mpr hl) hh
      exact ⟨z,(hm z).mpr ⟨mem_range.mp hz,h₃,h₄⟩,h₅⟩
    intro i _ j _ r hr hij
    exact ((Nat.mod_modEq _ 4).of_dvd hr).trans
      ((hij.mul_left 2).trans ((Nat.mod_modEq _ 4).of_dvd hr).symm)
  intro i hi
  obtain ⟨hl,h₃,h₄⟩ := (hm i).mp hi
  rw [marked _ (hf i).1,ite_eq_left (hf i).2,shape hx hy (by omega) h₀ h₁ hl h₃.symm h₄.symm]

theorem valid : Supports Family.size rows 4 keep := by
  intro a
  by_cases h : good (V a)
  · exact PriceLe.refl ⟨a,h,rfl⟩
  apply (simplify h).trans
  rintro _ rfl
  exact PriceLe.refl included

end
end Frontier.Frozen.Four
