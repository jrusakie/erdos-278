import Frontier.Compact.Box
import Mathlib.Data.Fintype.EquivFin

/-! Compact compression only needs finite support of the demands.
This also covers executable examples indexed by all natural numbers. -/
namespace Frontier.Hybrid
open Finset
open scoped Classical
noncomputable section

variable {V : Type*}

theorem finite_compress {d : V × V → ℕ} {D : Finset (V × V)} {a : V → ℕ} (S : Finset V)
    (hs : ∀ e ∈ D, e.1 ∈ S ∧ e.2 ∈ S) (h : Compact.Avoid d D a) :
    ∃ b, Compact.Avoid d D b ∧ Compact.Cheap D b := by
  let L := Fintype.equivFin (↥S)
  let : LinearOrder (↥S) := LinearOrder.lift' L L.injective
  let g : (↥S × ↥S) → V × V := fun e => (e.1.val,e.2.val)
  have hg : Function.Injective g := fun _ _ he =>
    Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  let E := univ.filter (fun f => g f ∈ D)
  have hh : Compact.Avoid (fun f => d (g f)) E (fun i => a i.val) :=
    fun f hf => h _ (mem_filter.mp hf).2
  obtain ⟨z,hz,hc⟩ := Compact.compress hh
  let b := fun i => if hi : i ∈ S then z ⟨i,hi⟩ else 0
  refine ⟨b,?_,?_⟩
  · intro e he
    obtain ⟨hi,hj⟩ := hs e he
    let f : ↥S × ↥S := (⟨e.1,hi⟩,⟨e.2,hj⟩)
    simp only [b,dite_eq_left hi,dite_eq_left hj]
    exact hz f (mem_filter.mpr ⟨mem_univ _,he⟩)
  · intro T
    let U := univ.filter fun i : ↥S => i.val ∈ T
    have hu : U.image Subtype.val ⊆ T := by
      intro i hi
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp hu).2
    have hp : (∏ i ∈ T, (b i+1)) = ∏ i ∈ U, (z i+1) := by
      rw [← prod_subset hu]
      · rw [prod_image Subtype.val_injective.injOn]
        exact prod_congr rfl fun i _ => by simp [b,i.property]
      · intro i hi hne
        have hn : i ∉ S := fun hs => hne
          (mem_image.mpr ⟨⟨i,hs⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩)
        simp [b,hn]
    rw [hp]
    apply (hc U).trans
    apply Nat.pow_le_pow_right (by decide)
    rw [← card_image_of_injective _ hg]
    apply card_le_card
    intro e he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    obtain ⟨hd,hm⟩ := Compact.in_incident.mp hf
    exact Compact.in_incident.mpr ⟨(mem_filter.mp hd).2,
      hm.imp (fun h : f.1 ∈ U => (mem_filter.mp h).2) (fun h : f.2 ∈ U => (mem_filter.mp h).2)⟩

end
end Frontier.Hybrid
