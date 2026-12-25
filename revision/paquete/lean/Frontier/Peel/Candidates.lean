import Frontier.Peel.Schedule
import Frontier.Compact.Monotone

/-! A list determined by the moduli and a free cutoff. It contains
a representative of every attainable minimal meeting graph. -/
namespace Frontier.Peel
open Finset
open scoped Classical
noncomputable section

def exponent (T r : ℕ) := r*(r-1)/T + T.primesLE.card * (2*r)

variable {I : Type*} [Fintype I] {n : I → ℕ} {T : ℕ}

def candidates (T : ℕ) (n : I → ℕ) :=
  let l := schedule T (Fintype.card I) (height n)
  tree l univ.offDiag n (weight l * period n)

theorem initial (I : Type*) [Fintype I] : Simple (univ : Finset I).offDiag := by
  intro i j h
  simp only [mem_offDiag,mem_univ,true_and] at h ⊢
  exact ⟨h,h.symm⟩

theorem candidates_size (hT : 0 < T) (n : I → ℕ) :
    (candidates T n).length ≤ (Fintype.card I + 1)^exponent T (Fintype.card I) := by
  apply (tree_bound hT (planned _ _ _) (initial I) n _).trans
  apply Nat.pow_le_pow_right (Nat.succ_pos _)
  rw [offDiag_card,card_univ,exponent,Nat.mul_sub_one]
  exact Nat.add_le_add_left (fuel_bound _ _ _) _

theorem dominate (T : ℕ) (hn : ∀ i, 0 < n i) (a : I → ℕ) :
    ∃ b ∈ candidates T n, Compact.Nested n univ b a := by
  let l := schedule T (Fintype.card I) (height n)
  have hl : PlanOk T (Fintype.card I) l := planned _ _ _
  have hq : 0 < weight l * period n := Nat.mul_pos (weight_pos hl) (span_pos hn _)
  obtain ⟨b,hb,he⟩ := tree_cover hl hn hq
    (fun i => (show n i ∣ period n from dvd_lcm (mem_univ i)).trans (dvd_mul_left _ _))
    (dvd_mul_right _ _) (stripped hn T _) (initial I) a
  refine ⟨b,hb,?_⟩
  intro i hi j hj h
  by_cases hh : i = j
  · subst j; exact Nat.ModEq.refl _
  exact he i j (mem_offDiag.mpr ⟨hi,hj,hh⟩) h

theorem dominates_area (T : ℕ) (hn : ∀ i, 0 < n i) (a : I → ℕ) :
    ∃ b ∈ candidates T n, (Compact.area n univ a).card ≤ (Compact.area n univ b).card := by
  obtain ⟨b,hb,he⟩ := dominate T hn a
  exact ⟨b,hb,Compact.transfer hn he⟩

end
end Frontier.Peel
