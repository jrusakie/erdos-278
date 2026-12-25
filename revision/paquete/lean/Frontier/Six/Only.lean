import Frontier.Six.Union

/-! No second distinct meeting pair can be hidden in a multiple
intersection. The old excess of multiplicity is paid pointwise. -/
namespace Frontier.Six
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {m : ℕ} {n a b x y : I → ℕ}
variable {S T U V : Finset I} {i j u v : I} {B : Finset (Finset I)} {C : List (I → ℕ)}
open Compact

omit [Fintype I] in
theorem move {M : I → Finset ℕ} (he : i ≠ j) {z : ℕ} (hz : z ∈ M u) :
    ∃ k, (k=u ∨ (u=i ∧ k=j)) ∧ z ∈ remove M i j k := by
  by_cases hu : u=i
  · subst u
    by_cases hj : z ∈ M j
    · exact ⟨j,Or.inr ⟨rfl,rfl⟩,by rwa [remove,ite_eq_right he.symm]⟩
    exact ⟨i,Or.inl rfl,by rw [remove,ite_eq_left rfl]; exact mem_sdiff.mpr ⟨hz,hj⟩⟩
  exact ⟨u,Or.inl rfl,by rwa [remove,ite_eq_right hu]⟩

omit [Fintype I] in
theorem kept {M : I → Finset ℕ} {z : ℕ} (hz : z ∈ remove M i j u) :
    z ∈ M u ∧ (u=i → z ∉ M j) := by
  by_cases hu : u=i
  · subst u
    rw [remove,ite_eq_left rfl,mem_sdiff] at hz
    exact ⟨hz.1,fun _ => hz.2⟩
  rw [remove,ite_eq_right hu] at hz
  exact ⟨hz,fun he => (hu he).elim⟩

theorem lone (hn : ∀ i, 0 < n i) (he : i ≠ j) :
    (∀ u v, u ≠ v → Disjoint (remove (mark n univ a) i j u) (remove (mark n univ a) i j v)) ↔
      Only n a i j := by
  constructor
  · intro h u v huv hm
    obtain ⟨z,hz⟩ := (Peel.mark_meeting hn (mem_univ _) (mem_univ _)).mpr hm
    obtain ⟨k,hk,h₁⟩ := move he (mem_inter.mp hz).1
    obtain ⟨l,hl,h₂⟩ := move he (mem_inter.mp hz).2
    have hh : k=l := by
      by_contra ht
      exact disjoint_left.mp (h k l ht) h₁ h₂
    rcases hk with hku|⟨hui,hkj⟩ <;> rcases hl with hlv|⟨hvi,hlj⟩
    · exact (huv (hku.symm.trans (hh.trans hlv))).elim
    · exact Or.inr ⟨hku.symm.trans (hh.trans hlj),hvi⟩
    · exact Or.inl ⟨hui,hlv.symm.trans (hh.symm.trans hkj)⟩
    exact (huv (hui.trans hvi.symm)).elim
  intro ho u v huv
  apply disjoint_left.mpr
  intro z hz hw
  obtain ⟨h₁,h₂⟩ := kept hz
  obtain ⟨h₃,h₄⟩ := kept hw
  have hh := (Peel.mark_meeting hn (mem_univ u) (mem_univ v)).mp ⟨z,mem_inter.mpr ⟨h₁,h₃⟩⟩
  rcases ho _ _ huv hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h₂ rfl h₃
  exact h₄ rfl h₁

end
end Frontier.Six
