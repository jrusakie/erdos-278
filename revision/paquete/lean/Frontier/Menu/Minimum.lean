import Frontier.Menu.Essential

/-! Any irredundant menu has least cardinality. -/
namespace Frontier.Menu
open Finset Relabel Separation
open scoped Classical
noncomputable section
variable {d B : ℕ} {u v z : Vector} {A U W : Set Vector} {S T : Finset Vector}

theorem unique (hd : 0 < d) (hu : Reduced d U) (hv : v ∈ U) (hz : z ∈ U)
    (hx : Equivalent d v u) (hy : Equivalent d z u) : v = z := by
  by_contra he
  apply hu v hv
  have h₁ := ((rigidity hd).mpr hx).1
  have h₂ := ((rigidity hd).mpr hy).2
  apply h₁.trans
  rintro _ rfl
  apply h₂.trans
  rintro _ rfl
  exact PriceLe.refl ⟨hz,fun h => he (Eq.symm h)⟩

theorem classes (hd : 0 < d) (hB : ∀ z ∈ A, mass d z ≤ B)
    (hu : Reduced d U) (hU : U ⊆ A) (hW : W ⊆ A)
    (h₁ : Generates d U A) (h₂ : Generates d W A) :
    ∀ v ∈ U, ∃ z ∈ W, Equivalent d v z :=
  fun v hv => must hd (hB v (hU hv)) (fun z hz => hB z (hW hz)) (hu v hv)
    (h₂ v (hU hv)) (fun z hz => h₁ z (hW hz))

theorem minimum (hd : 0 < d) (hB : ∀ z ∈ A, mass d z ≤ B)
    (hu : Reduced d (↑S)) (hU : (↑S : Set Vector) ⊆ A) (hW : (↑T : Set Vector) ⊆ A)
    (h₁ : Generates d (↑S) A) (h₂ : Generates d (↑T) A) : S.card ≤ T.card := by
  have he := classes hd hB hu hU hW h₁ h₂
  have hh (v : ↥S) : ∃ z : ↥T, Equivalent d v.val z.val := by
    obtain ⟨z,hz,h⟩ := he _ v.property
    exact ⟨⟨z,hz⟩,h⟩
  choose f hf using hh
  have hin : Function.Injective f := by
    intro x y heq
    have hx := hf x
    rw [heq] at hx
    exact Subtype.ext (unique hd hu x.property y.property hx (hf y))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hin

theorem drop (h : Generates d (↑S) A) (hz : ¬ Needed d (↑S) z) :
    Generates d (↑(S.erase z)) A := by
  unfold Needed at hz
  have he : (↑(S.erase z) : Set Vector) = (↑S : Set Vector) \ {z} := by
    ext x; simp [and_comm]
  rw [he]
  intro v hv
  apply (h v hv).trans
  intro u hu
  by_cases hu' : u = z
  · subst u; exact not_not.mp hz
  exact PriceLe.refl ⟨hu,hu'⟩

theorem reduce (h : Generates d (↑S) A) :
    ∃ T ⊆ S, Generates d (↑T) A ∧ Reduced d (↑T) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hr : Reduced d (↑S)
    · exact ⟨S,Subset.rfl,h,hr⟩
    unfold Reduced at hr
    push Not at hr
    obtain ⟨z,hz,he⟩ := hr
    obtain ⟨T,ht,hu,hv⟩ := ih _ (erase_ssubset hz) (drop h he)
    exact ⟨T,ht.trans (erase_subset _ _),hu,hv⟩

end
end Frontier.Menu
