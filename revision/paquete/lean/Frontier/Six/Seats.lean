import Frontier.Six.Collision

/-! Number rows independently on each parity, identifying just
the requested two rows on the larger side. -/
namespace Frontier.Six
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {m : ℕ} {n a b x y : I → ℕ}
variable {S T U V : Finset I} {i j u v : I} {B : Finset (Finset I)} {C : List (I → ℕ)}

def number (S : Finset I) (i : I) := if h : i ∈ S then
  (Fintype.equivFin ↥S ⟨i,h⟩).val else 0

def identify (i j u : I) := if u=j then i else u

def place (S : Finset I) (i j u : I) :=
  if u ∈ S then number (S.erase j) (identify i j u) else number (univ \ S) u

omit [Fintype I] in
theorem number_lt (hi : i ∈ S) : number S i < S.card := by
  rw [number,dite_eq_left hi,← Fintype.card_coe]
  exact Fin.isLt _

omit [Fintype I] in
theorem number_inj (hi : i ∈ S) (hj : j ∈ S) (he : number S i = number S j) : i=j := by
  rw [number,dite_eq_left hi,number,dite_eq_left hj] at he
  exact congrArg Subtype.val ((Fintype.equivFin ↥S).injective (Fin.ext he))

omit [Fintype I] in
theorem identify_mem (hi : i ∈ S) (he : i ≠ j) (hu : u ∈ S) : identify i j u ∈ S.erase j := by
  by_cases hh : u = j
  · rw [identify,ite_eq_left hh]
    exact mem_erase.mpr ⟨he,hi⟩
  rw [identify,ite_eq_right hh]
  exact mem_erase.mpr ⟨hh,hu⟩

theorem place_lt (h : Shape m n) (hs : S.card = m+1) (hi : i ∈ S) (hj : j ∈ S)
    (he : i ≠ j) (u : I) : place S i j u < m := by
  unfold place
  split
  next hu =>
    have := number_lt (identify_mem hi he hu)
    have := card_erase_add_one hj
    omega
  next hu =>
    have ht := number_lt (mem_sdiff.mpr ⟨mem_univ _,hu⟩ : u ∈ univ \ S)
    rw [card_sdiff_of_subset (subset_univ _),card_univ,h.size] at ht
    omega

theorem place_inj (hi : i ∈ S) (he : i ≠ j) (huv : u ≠ v) (hs : u ∈ S ↔ v ∈ S)
    (h : place S i j u = place S i j v) : u=i ∧ v=j ∨ u=j ∧ v=i := by
  by_cases hu : u ∈ S
  · rw [place,place,ite_eq_left hu,ite_eq_left (hs.mp hu)] at h
    have hh := number_inj (identify_mem hi he hu) (identify_mem hi he (hs.mp hu)) h
    by_cases h₁ : u = j
    · have h₂ : v ≠ j := fun hv => huv (h₁.trans hv.symm)
      rw [identify,identify,ite_eq_left h₁,ite_eq_right h₂] at hh
      exact Or.inr ⟨h₁,hh.symm⟩
    by_cases h₂ : v = j
    · rw [identify,identify,ite_eq_right h₁,ite_eq_left h₂] at hh
      exact Or.inl ⟨hh,h₂⟩
    rw [identify,identify,ite_eq_right h₁,ite_eq_right h₂] at hh
    exact (huv hh).elim
  have hv := hs.not.mp hu
  rw [place,place,ite_eq_right hu,ite_eq_right hv] at h
  exact (huv (number_inj (mem_sdiff.mpr ⟨mem_univ _,hu⟩) (mem_sdiff.mpr ⟨mem_univ _,hv⟩) h)).elim

end
end Frontier.Six
