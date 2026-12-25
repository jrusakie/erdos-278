import Frontier.Abundant.Coordinates
import Frontier.Abundant.Count
import Frontier.Anchor.Density

/-! A closed maximum on inputs with a falling factorial number
of different attainable values on inclusion-minimal graphs. -/
namespace Frontier.Abundant
open Finset Orbit Anchor
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
variable {H : Finset I} {D : Finset ℕ} {M : ℕ}
theorem complete (hp : Private n s d) (h : Groups n s H d D)
    (hf : Frame n s d D (strong n s H d)) :
    Full n (s \ H) d D (place n d D (strong n s H d)) := by
  refine ⟨h.size,?_⟩
  intro q hq i hi j hj he
  have hh := works hf q hq
  have hi' : i ∈ group n (s \ H) d q := hi
  have hj' : j ∈ group n (s \ H) d q := hj
  obtain ⟨w,_,hw,_⟩ := weak hp h hq
  by_contra hn
  by_cases hk : j = w
  · have hm : i ≠ w := fun hu => hn (hu.trans hk.symm)
    have ht := mem_filter.mp hj'
    exact hh j (sdiff_subset ht.1) (dvd_of_eq ht.2.symm) i
      (hw.symm ▸ mem_erase.mpr ⟨hm,hi'⟩) (Ne.symm hn) (Eq.symm he)
  have ht := mem_filter.mp hi'
  exact hh i (sdiff_subset ht.1) (dvd_of_eq ht.2.symm) j
    (hw.symm ▸ mem_erase.mpr ⟨hk,hj'⟩) hn he

open Filter CongruenceCovering
variable [Fintype I]

theorem separation (hp : Private n univ d) (h : Groups n univ H d D)
    (hu : Large n univ H d D M) (hl : ∀ i ∈ H, H.card * M^2 < rest n d i) :
    let G := strong n univ H d
    let a := place n d D G
    let δ := Anchor.density n H d D G
    d.descFactorial H.card ≤ (values n univ).card ∧
    IsGreatest {ρ : ℝ | ∃ b : I → ℤ, HasNatDensity {x : ℕ | Covered n b x} ρ} δ ∧
    HasNatDensity {x : ℕ | Covered n (fun i => (a i : ℤ)) x} δ ∧
    (∀ b : I → ℤ, HasNatDensity {x : ℕ | Covered n b x} δ ↔
      Target n univ d D G (reduce n b)) ∧
    ∀ f : ↥H → Fin d, Minimal n univ (fill a H f) ∧
      ∀ g, Compact.Nested n univ (fill a H f) (fill a H g) → f = g := by
  have hf := frame hp h hu.short hl
  have ha := complete hp h hf
  have ho : ∀ q ∈ D, Disjoint (strong n univ H d q) H := fun q _ => nonlong q
  exact ⟨count hp h.shape ha hu,Anchor.maximum hp hf h.shape ho,Anchor.attained hp hf h.shape ho,
    equality hp hf h.shape ho,antichain hp h.shape ha⟩

end
end Frontier.Abundant
