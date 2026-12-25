import Frontier.Route.Retarget

namespace Frontier.Route
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} {n a : I → ℕ} {i j : I}

theorem adding (h : ¬ graph n a i j) :
    Missing (graph n a) (addPair (graph n a) i j) i j := by
  intro x y
  have hn : ¬(graph n a x y ∧ (x=i ∧ y=j ∨ x=j ∧ y=i)) := by
    rintro ⟨hx,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact h hx
    · exact h ((symmetric _ _ _ _).mpr hx)
  unfold addPair
  tauto

variable [Fintype I]

theorem support {F : Mask I} (hij : i ≠ j) {s : Finset I} (hi : i ∈ s) (hj : j ∈ s)
    (h : Clique (addPair F i j) s) : s ⊆ insert i (localSet F i j) := by
  intro k hk
  by_cases hki : k = i
  · exact mem_insert.mpr (.inl hki)
  by_cases hkj : k = j
  · exact mem_insert_of_mem (near.mpr (.inl hkj))
  have h₁ := h _ hi _ hk
  have h₂ := h _ hj _ hk
  simp only [addPair] at h₁ h₂
  exact mem_insert_of_mem (near.mpr (.inr (by tauto)))

theorem first_safe (hn : ∀ i, 0 < n i) (h : ¬ graph n a i j) :
    Step n (graph n a) (addPair (graph n a) i j) := by
  let W := insert i (localSet (graph n a) i j)
  obtain ⟨b,hb⟩ := model hn h
  have he (t : Finset I) (hi : i ∈ t) (hj : j ∈ t) :
      Clique (addPair (graph n a) i j) t ↔ t ⊆ W ∧ Clique (graph n b) t := by
    constructor
    · intro hc
      have hh := support (outside h) hi hj hc
      exact ⟨hh,fun _ h₁ _ h₂ => (hb _ (hh h₁) _ (hh h₂)).mp (hc _ h₁ _ h₂)⟩
    · rintro ⟨hh,hc⟩ _ h₁ _ h₂
      exact (hb _ (hh h₁) _ (hh h₂)).mpr (hc _ h₁ _ h₂)
  have := change (adding h) he
  have := submodular hn b W (outside h)
  exact ⟨by omega,i,j,outside h,.inr (.inl ⟨rfl,rfl⟩),.inr (.inr ⟨rfl,rfl⟩),adding h⟩

end
end Frontier.Route
