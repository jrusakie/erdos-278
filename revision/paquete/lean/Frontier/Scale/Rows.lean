import Frontier.Scale.Columns
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum

/-! Rows are indexed separately to avoid any assumptions about
the elements of their eventual image. -/
namespace Frontier.Scale
open Finset
open scoped Classical
noncomputable section
variable {k t m r : ℕ} {D : Finset ℕ}
abbrev Short (D : Finset ℕ) := Σ q : ↥D, Fin q.val
abbrev Rows (D : Finset ℕ) (m : ℕ) := Short D ⊕ Fin m

def longs (D : Finset ℕ) (m : ℕ) : Finset (Rows D m) :=
  univ.image Sum.inr

theorem short_size (D : Finset ℕ) : Fintype.card (Short D) = short D := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact sum_attach D (fun q => q)

theorem size (D : Finset ℕ) (m : ℕ) : Fintype.card (Rows D m) = short D + m := by
  rw [Fintype.card_sum,short_size,Fintype.card_fin]

theorem long_size (D : Finset ℕ) (m : ℕ) : (longs D m).card = m := by
  rw [longs,card_image_of_injective _ Sum.inr_injective,card_univ,Fintype.card_fin]

theorem mem_short (i : Short D) : Sum.inl i ∉ longs D m := by simp [longs]

theorem mem_long (i : Fin m) : Sum.inr i ∈ longs D m := mem_image.mpr ⟨i,mem_univ _,rfl⟩

def shared (D : Finset ℕ) (m : ℕ) : Rows D m → ℕ
  | .inl i => i.1.val
  | .inr _ => period D

theorem shared_dvd (i : Rows D m) : shared D m i ∣ period D := by
  cases i with
  | inl i => exact dvd_prod_of_mem _ i.1.property
  | inr i => exact dvd_refl _

variable {i : Rows D m}

theorem long_low (hi : i ∈ longs D m) : shared D m i = period D := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  rfl

theorem short_low (hi : i ∈ univ \ longs D m) : shared D m i ∈ D := by
  cases i with
  | inl i => exact i.1.property
  | inr i => exact False.elim ((mem_sdiff.mp hi).2 (mem_long i))

theorem letters (q : ↥D) (m : ℕ) :
    ((univ \ longs D m).filter fun i => shared D m i = q.val).card = q.val := by
  let f (j : Fin q.val) : Rows D m := Sum.inl ⟨q,j⟩
  have hf : Function.Injective f := by
    intro i j he
    exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj he)).2
  have hs : ((univ \ longs D m).filter fun i => shared D m i = q.val) = univ.image f := by
    ext x
    constructor
    · intro hx
      obtain ⟨hh,he⟩ := mem_filter.mp hx
      rcases x with ⟨p,j⟩|j
      · have hk : p = q := Subtype.ext he
        subst p
        exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
      exact False.elim ((mem_sdiff.mp hh).2 (mem_long j))
    intro hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,mem_short _⟩,rfl⟩
  rw [hs,card_image_of_injective _ hf,card_univ,Fintype.card_fin]

end
end Frontier.Scale
