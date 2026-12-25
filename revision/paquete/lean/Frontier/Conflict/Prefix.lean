import Frontier.Conflict.Split
import Frontier.Conflict.Compute

/-! A prefix is allowed to replace a different prefix so long as
one entire suffix suffices for all subfamilies. -/
namespace Frontier.Conflict
open Finset Peel
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {n a b x y : I → ℕ}
variable {G H J C S T U : Edges I} {e : I × I} {i j : I} {d p : ℕ}

def Replaces (n : I → ℕ) (d : ℕ) (x y : I → ℕ) :=
  ∀ a, Fits n d y a → ∃ b, Fits n d x b ∧ Compact.Nested n univ b a

def key (n : I → ℕ) (d : ℕ) (x : I → ℕ) :=
  compute (rest n d) (state n d x)

theorem realize (hn : ∀ i, 0 < n i) (hd : 0 < d) (ha : Fits n d x a) (G : Edges I) :
    ∃ b, outcome (rest n d) (remain G n d x) b = outcome n G a := by
  obtain ⟨b,hb⟩ := represent hn hd ha
  refine ⟨b,?_⟩
  rw [← split hn hd,outcome,outcome,same hb]

theorem state_iff (hn : ∀ i, 0 < n i) (hd : 0 < d) :
    Replaces n d x y ↔ Better (rest n d) (state n d x) (state n d y) := by
  unfold state
  constructor
  · intro h a
    obtain ⟨b,hb,he⟩ := h _ (full _ _ y a hn hd)
    obtain ⟨u,hu⟩ := realize hn hd hb univ.offDiag
    refine ⟨u,?_⟩
    rw [hu,← split hn hd]
    exact nested.mp he
  intro h a ha
  obtain ⟨u,hu⟩ := realize hn hd ha univ.offDiag
  obtain ⟨b,hb⟩ := h u
  refine ⟨_,full _ _ x b hn hd,nested.mpr ?_⟩
  rw [split hn hd,← hu]
  exact hb

theorem key_eq (hn : ∀ i, 0 < n i) (d : ℕ) (x : I → ℕ) :
    key n d x = core (rest n d) (state n d x) :=
  computed (fun i => residual_pos (hn i) d) _

theorem criterion (hn : ∀ i, 0 < n i) (hd : 0 < d) :
    Replaces n d x y ↔ key n d x ⊆ key n d y := by
  rw [state_iff hn hd,key_eq hn,key_eq hn,compare]

theorem equivalent (hn : ∀ i, 0 < n i) (hd : 0 < d) :
    Replaces n d x y ∧ Replaces n d y x ↔ key n d x = key n d y := by
  rw [criterion hn hd,criterion hn hd]
  exact ⟨fun h => Subset.antisymm h.1 h.2,fun h => ⟨h.subset,h.symm.subset⟩⟩

end
end Frontier.Conflict
