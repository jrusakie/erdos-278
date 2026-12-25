import Frontier.Abundant.Recognize

/-! No external tree, placement, unknown parameter or enumeration
of the product of the low alphabets in either output. -/
namespace Frontier.Abundant
open Finset Orbit Anchor
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
variable {H : Finset I} {D : Finset ℕ} {M : ℕ}
open Filter CongruenceCovering
variable [Fintype I]

def residues (n : I → ℕ) :=
  assign n univ (longRows n univ) (shared n univ) (columns n univ)

def holes (n : I → ℕ) :=
  formula n univ (longRows n univ) (shared n univ) (columns n univ) (residues n)

def answer (n : I → ℕ) : ℝ := ((period n - holes n : ℕ) : ℝ) / period n

def optimalGraph (n : I → ℕ) :=
  Target n univ (shared n univ) (columns n univ)
    (strong n univ (longRows n univ) (shared n univ))

theorem reduced (h : Recognized n univ) (i : I) : residues n i < n i := by
  rw [residues,assign]
  split
  · rename_i hq
    exact (label_lt (h.frame.blocks _ hq) _ _).trans_le
      (Nat.le_of_dvd (h.privatePart.pos _) (Nat.gcd_dvd_left _ _))
  exact h.privatePart.pos i

theorem correct (h : Recognized n univ) :
    IsGreatest {δ : ℝ | ∃ b : I → ℤ, HasNatDensity {x : ℕ | Covered n b x} δ} (answer n) ∧
    HasNatDensity {x : ℕ | Covered n (fun i => (residues n i : ℤ)) x} (answer n) ∧
    (∀ i, residues n i < n i) ∧
    ∀ b : I → ℤ, HasNatDensity {x : ℕ | Covered n b x} (answer n) ↔ optimalGraph n (reduce n b) := by
  have hp := h.privatePart
  have hg := h.groups
  have hf := h.frame
  have ho : ∀ q ∈ columns n univ, Disjoint (strong n univ (longRows n univ) (shared n univ) q)
      (longRows n univ) := fun q _ => nonlong q
  have he : answer n = Anchor.density n (longRows n univ) (shared n univ) (columns n univ)
      (strong n univ (longRows n univ) (shared n univ)) := by
    rw [answer,holes,residues,same_value hp hg hf]
    rfl
  rw [he]
  refine ⟨Anchor.maximum hp hf hg.shape ho,?_,reduced h,Anchor.equality hp hf hg.shape ho⟩
  have hh : (clear n univ (residues n)).card =
      result n univ (longRows n univ) (shared n univ) (columns n univ)
        (strong n univ (longRows n univ) (shared n univ)) := by
    rw [← (closed hp hf hg.shape ho).1]
    exact Nat.le_antisymm (ranked hp hf _) (Anchor.winner hp hf _)
  rw [clear_size] at hh
  have hl := lift_complement n (residues n)
  rw [hh] at hl
  rw [Anchor.density,← Nat.eq_sub_of_add_eq hl]
  exact limits hp.pos _

end
end Frontier.Abundant
