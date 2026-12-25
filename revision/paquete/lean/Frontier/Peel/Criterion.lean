import Frontier.Peel.Expose
import Frontier.Peel.Uniform

/-! No change in labels between samples. A list is fixed before
the nonnegative sample weights or even the samples are specified. -/
namespace Frontier.Peel
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I]

def Dominates (n : I → ℕ) (C : List (I → ℕ)) :=
  ∀ a : I → ℕ, ∃ b ∈ C, Compact.Nested n univ b a

def Universal (n : I → ℕ) (C : List (I → ℕ)) :=
  ∀ (F : Finset (Finset I)) (w : Finset I → ℝ), (∀ s ∈ F, 0 ≤ w s) →
    ∃ b ∈ C, ∀ a : I → ℕ, joint n a F w ≤ joint n b F w

def Pairwise (n : I → ℕ) (C : List (I → ℕ)) :=
  ∀ F : Finset (Finset I), (∀ s ∈ F, s.card = 2) →
    ∃ b ∈ C, ∀ a : I → ℕ, (∑ s ∈ F, fraction n a s) ≤ ∑ s ∈ F, fraction n b s

variable {n : I → ℕ} {C : List (I → ℕ)}

theorem implements (hn : ∀ i, 0 < n i) (h : Dominates n C) : Universal n C := by
  intro F w hw
  obtain ⟨x,hx,_⟩ := h (fun _ => 0)
  obtain ⟨b,hb,hm⟩ := exists_max_image C.toFinset (fun a => joint n a F w)
    ⟨x,List.mem_toFinset.mpr hx⟩
  refine ⟨b,List.mem_toFinset.mp hb,?_⟩
  intro a
  obtain ⟨c,hc,he⟩ := h a
  exact (weighted hn he F hw).trans (hm c (List.mem_toFinset.mpr hc))

omit [Fintype I] in
theorem pairs (h : Universal n C) : Pairwise n C := by
  intro F _
  obtain ⟨b,hb,he⟩ := h F (fun _ => 1) (fun _ _ => zero_le_one)
  exact ⟨b,hb,by simpa only [joint,one_mul] using he⟩

theorem necessary (hn : ∀ i, 0 < n i) (h : Pairwise n C) : Dominates n C := by
  intro a
  obtain ⟨b,hb,he⟩ := h (tests n a) (fun _ hs => two_only n a hs)
  exact ⟨b,hb,(expose hn a b).mp (he a)⟩

theorem criterion (hn : ∀ i, 0 < n i) (C : List (I → ℕ)) :
    (Universal n C ↔ Dominates n C) ∧ (Pairwise n C ↔ Dominates n C) :=
  ⟨⟨fun h => necessary hn (pairs h),implements hn⟩,⟨necessary hn,fun h => pairs (implements hn h)⟩⟩

theorem trials_universal (hn : ∀ i, 0 < n i) : Universal n (trials n) :=
  implements hn (trials_cover hn)

end
end Frontier.Peel
