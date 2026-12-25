import Frontier.Conflict.Prefix

/-! Full necessity even for sums of pair densities, and simultaneous
sufficiency for nonnegative weights on all subfamilies. The underlying
moduli in each score are the original ones. -/
namespace Frontier.Conflict
open Finset Peel
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {n a b x y : I → ℕ}
variable {G H J C S T U : Edges I} {e : I × I} {i j : I} {d p : ℕ}

def PairTests (n : I → ℕ) (d : ℕ) (x y : I → ℕ) :=
  ∀ F : Finset (Finset I), (∀ s ∈ F, s.card = 2) → ∀ a, Fits n d y a →
    ∃ b, Fits n d x b ∧ (∑ s ∈ F, fraction n a s) ≤ ∑ s ∈ F, fraction n b s

def Scores (n : I → ℕ) (d : ℕ) (x y : I → ℕ) :=
  ∀ F : Finset (Finset I), ∀ w : Finset I → ℝ, (∀ s ∈ F, 0 ≤ w s) → ∀ a, Fits n d y a →
    ∃ b, Fits n d x b ∧ Peel.joint n a F w ≤ Peel.joint n b F w

theorem sufficient (hn : ∀ i, 0 < n i) (h : Replaces n d x y) : Scores n d x y := by
  intro F w hw a ha
  obtain ⟨b,hb,he⟩ := h a ha
  exact ⟨b,hb,Peel.weighted hn he F hw⟩

omit [Fintype I] in
theorem pairs (h : Scores n d x y) : PairTests n d x y := by
  intro F _ a ha
  obtain ⟨b,hb,he⟩ := h F (fun _ => 1) (fun _ _ => zero_le_one) a ha
  exact ⟨b,hb,by simpa only [Peel.joint,one_mul] using he⟩

theorem necessary (hn : ∀ i, 0 < n i) (h : PairTests n d x y) : Replaces n d x y := by
  intro a ha
  obtain ⟨b,hb,he⟩ := h (tests n a) (fun _ hs => two_only n a hs) a ha
  exact ⟨b,hb,(expose hn a b).mp he⟩

theorem queries (hn : ∀ i, 0 < n i) (hd : 0 < d) :
    (Scores n d x y ↔ key n d x ⊆ key n d y) ∧
    (PairTests n d x y ↔ key n d x ⊆ key n d y) := by
  rw [← criterion hn hd]
  exact ⟨⟨fun h => necessary hn (pairs h),sufficient hn⟩,
    ⟨necessary hn,fun h => pairs (sufficient hn h)⟩⟩

theorem separates (hn : ∀ i, 0 < n i) (hd : 0 < d) (hk : ¬key n d x ⊆ key n d y) :
    ∃ a, Fits n d y a ∧ ∃ F : Finset (Finset I), (∀ s ∈ F, s.card = 2) ∧
      ∀ b, Fits n d x b → (∑ s ∈ F, fraction n b s) < ∑ s ∈ F, fraction n a s := by
  have hh : ¬Replaces n d x y := fun h => hk ((criterion hn hd).mp h)
  unfold Replaces at hh
  push Not at hh
  obtain ⟨a,ha,he⟩ := hh
  refine ⟨a,ha,tests n a,fun _ hs => two_only n a hs,?_⟩
  intro b hb
  exact lt_of_not_ge (fun h => he b hb ((expose hn a b).mp h))

end
end Frontier.Conflict
