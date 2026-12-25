import Frontier.Abundant.Antichain
import Frontier.Abundant.Decode
import Mathlib.Data.Fintype.CardEmbedding

/-! A falling factorial lower bound on the number of different
hole counts of inclusion-minimal graphs on the very same rows. -/
namespace Frontier.Abundant
open Finset Orbit Anchor
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
variable {H : Finset I} {D : Finset ℕ} {M : ℕ}
def values (n : I → ℕ) (s : Finset I) :=
  (range (spanOf n s + 1)).filter fun k =>
    ∃ a : I → ℕ, Minimal n s a ∧ (clear n s a).card = k

theorem words (s : Finset I) (a : I → ℕ) (f : ↥H ↪ Fin d) :
    Injection s H d a (fill a H f) := by
  refine ⟨fun i hi => fixed_at _ _ hi,fun i hi => ?_,?_⟩
  · rw [fill,dite_eq_left hi]
    exact (f ⟨i,hi⟩).isLt
  intro i hi j hj he
  rw [fill,dite_eq_left (show i ∈ H from hi),fill,dite_eq_left (show j ∈ H from hj)] at he
  exact congrArg Subtype.val (f.injective (Fin.ext he))

theorem count (hp : Private n s d) (h : Shape n s d D H) (ha : Full n (s \ H) d D a)
    (hu : Large n s H d D M) :
    d.descFactorial H.card ≤ (values n s).card := by
  have hh (f : ↥H ↪ Fin d) : (clear n s (fill a H f)).card ∈ values n s := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),
      _,(antichain hp h ha f).1,rfl⟩
    exact (card_le_card (filter_subset _ _)).trans_eq (card_range _)
  let F := fun f : ↥H ↪ Fin d => (⟨_,hh f⟩ : ↥(values n s))
  have hi : Function.Injective F := by
    intro f g he
    have hc : (clear n s (fill a H f)).card = (clear n s (fill a H g)).card :=
      congrArg Subtype.val he
    ext i
    have hm := decode hp h ha hu i.property (words s a f) (words s a g)
      (congrArg (· % rest n d i.val) hc)
    rw [word,word] at hm
    exact hm
  simpa only [Fintype.card_embedding_eq,Fintype.card_coe,Fintype.card_fin] using
    Fintype.card_le_of_injective F hi

end
end Frontier.Abundant
