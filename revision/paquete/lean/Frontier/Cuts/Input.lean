import Frontier.Cuts.Write
import Frontier.Cuts.Bipartition
import Frontier.Bags.Answer

/-! The exact finite-set input and integer residues from the question. -/
namespace Frontier.Cuts
open Finset Six Compact Peel
open scoped Classical
noncomputable section

variable {r N B : ℕ} {F : Fin r → Fin r → Prop} {n a b : Fin r → ℕ}
variable {i j k : Fin r} {e : Fin r × Fin r}
open Filter CongruenceCovering Erdos278

def input (n : Fin r → ℕ) := univ.image n
def row (n : Fin r → ℕ) (i : Fin r) : ↥(input n) := ⟨n i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩

theorem Model.bijective (h : Model F n N B) : Function.Bijective (row n) := by
  refine ⟨fun i j he => h.simple (congrArg Subtype.val he),?_⟩
  rintro ⟨x,hx⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact ⟨i,rfl⟩

theorem Model.input_pos (h : Model F n N B) : ∀ p ∈ input n, 0 < p := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact h.live _

def CoveredAt (n : Fin r → ℕ) (a : ↥(input n) → ℤ) :=
  {x : ℕ | Covered (fun i : ↥(input n) => i.val) a x}

theorem Model.pull (h : Model F n N B) (a : ↥(input n) → ℤ) :
    CoveredAt n a = {x : ℕ | Covered n (a ∘ row n) x} := by
  ext x
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨j,rfl⟩ := h.bijective.2 i
    exact ⟨j,hi⟩
  rintro ⟨i,hi⟩
  exact ⟨row n i,hi⟩

theorem Model.reindex (h : Model F n N B) :
    {δ : ℝ | ∃ a : ↥(input n) → ℤ, HasNatDensity (CoveredAt n a) δ} =
    {δ : ℝ | ∃ b : Fin r → ℤ, HasNatDensity {x : ℕ | Covered n b x} δ} := by
  ext δ
  constructor
  · rintro ⟨a,ha⟩
    rw [h.pull a] at ha
    exact ⟨_,ha⟩
  rintro ⟨b,hb⟩
  let e := Equiv.ofBijective (row n) h.bijective
  have he : b ∘ e.symm ∘ row n = b := funext fun i => congrArg b (e.symm_apply_apply i)
  refine ⟨b ∘ e.symm,?_⟩
  rw [h.pull,Function.comp_assoc,he]
  exact hb

def decode (n : Fin r → ℕ) (a : ↥(input n) → ℤ) :=
  side (reduce n (a ∘ row n))

def size (F : Fin r → Fin r → Prop) (n : Fin r → ℕ) (N : ℕ) (ρ : ℝ) :=
  (edges F).card - ⌈score n N ρ⌉₊

theorem Model.solve (h : Model F n N B) {ρ : ℝ}
    (hu : IsGreatest {δ : ℝ | ∃ a : ↥(input n) → ℤ, HasNatDensity (CoveredAt n a) δ} ρ) :
    IsGreatest (Set.range (across F)) (size F n N ρ) ∧
    ∀ a, HasNatDensity (CoveredAt n a) ρ → across F (decode n a) = size F n N ρ := by
  rw [h.reindex] at hu
  obtain ⟨ht,hh⟩ := h.answer hu
  obtain ⟨hl,he⟩ := maximum ht
  refine ⟨hl,?_⟩
  intro a ha
  rw [h.pull] at ha
  exact he _ (hh _ ha)

theorem reduction (hf : ∀ i j, F i j → F j i) :
    ∃ n N B, Model F n N B ∧ Scale.bits n ≤ lengthBound r ∧
      (∀ p ∈ input n, 0 < p) ∧ (input n).card = r ∧
      IsGreatest (Set.range (across F)) (size F n N (bag_value (input n))) ∧
      across F (decode n (bag_residues (input n))) = size F n N (bag_value (input n)) := by
  obtain ⟨n,N,B,h,hl⟩ := encode hf
  have ht := h.solve (bag_maximum _ h.input_pos)
  refine ⟨n,N,B,h,hl,h.input_pos,?_,ht.1,ht.2 _ (bag_witness _ h.input_pos).2⟩
  rw [input,card_image_of_injective _ h.simple,card_univ,Fintype.card_fin]

end
end Frontier.Cuts
