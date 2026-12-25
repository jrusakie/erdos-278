import Frontier.Anchor.Closed
import Mathlib.Data.Nat.GCD.BigOperators

/-! A common-interface allocation. Give d−1 designated rows separate
letters and put every remaining row in the last letter. The one-move
tests will turn out to be sufficient for global optimality. -/
namespace Frontier.Anchor
open Finset Orbit
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
structure Single (n : I → ℕ) (s : Finset I) (d : ℕ) (A : Finset I) : Prop where
  privatePart : Private n s d
  large : 1 < d
  full : ∀ i ∈ s, low n d i = d
  subset : A ⊆ s
  fill : A.card+1 = d

def Criterion (n : I → ℕ) (s : Finset I) (d : ℕ) (A : Finset I) :=
  ∀ j ∈ A, ∀ i ∈ s \ A, Strong (rest n d) ((s \ A).erase i) j

theorem Single.block (h : Single n s d A) (hc : Criterion n s d A) : Block n s d d A := by
  refine ⟨h.large,dvd_refl _,fun i hi => Or.inl (dvd_of_eq (h.full _ hi).symm),h.subset,
    fun j hj => h.full _ (h.subset hj),(by have := h.fill; omega),?_⟩
  have he : others n s d d A = s \ A := by
    ext i
    simp only [others,mem_filter,mem_sdiff]
    exact and_congr_right (fun hi => by rw [h.full i hi]; simp)
  rw [he]
  intro j hj i hi
  rw [show d - A.card = 1 by have := h.fill; omega,spread_one]
  exact hc _ hj _ hi

theorem Single.frame (h : Single n s d A) (hc : Criterion n s d A) :
    Frame n s d {d} (fun _ => A) := by
  refine ⟨fun q hq => ?_,fun q hq => ?_,?_,?_⟩
  · rw [mem_singleton.mp hq]
    exact h.block hc
  · exact h.fill.trans (mem_singleton.mp hq).symm
  · apply Nat.dvd_antisymm
    · exact dvd_lcm (f:=fun i : ↥({d} : Finset ℕ) => i.val)
        (mem_univ (⟨d,mem_singleton_self _⟩ : ↥({d} : Finset ℕ)))
    exact lcm_dvd fun i _ => dvd_of_eq (mem_singleton.mp i.property)
  intro q hq t ht _
  exact (mem_singleton.mp hq).trans (mem_singleton.mp ht).symm

theorem Single.blank (h : Single n s d A) : Block n s d d ∅ :=
  ⟨h.large,dvd_refl _,fun i hi => Or.inl (dvd_of_eq (h.full _ hi).symm),empty_subset _,
    by simp,by simpa using h.privatePart.dpos,by simp⟩

theorem sufficient (h : Single n s d A) (hc : Criterion n s d A) :
    Optimal n s (number A) := by
  have hu := winner h.privatePart (h.frame hc)
  have he (i) (hi : i ∈ s) : place n d {d} (fun _ => A) i = number A i := by
    simp [place,h.full i hi]
  intro b
  rw [clear_size,← agree n s he,← clear_size]
  exact hu b

end
end Frontier.Anchor
