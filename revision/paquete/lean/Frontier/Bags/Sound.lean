import Frontier.Bags.Back

/-! No numerical join combines incompatible witnesses. The labels
computed for one item work simultaneously for all its summands. -/
namespace Frontier.Bags
open Finset Sieve
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c : I → ℕ} {S A B U V : Finset I}
variable {F K : Finset (Finset I)} {i j : I} {d r p q t h w : ℕ}
open Frontier.Bags.Tree
variable {T L R : Tree I} {G : Peel.Edges I}
variable [Fintype I]

theorem sound (ht : Valid T) (hf : Fits n (Sieve.alphabet r h) (terms T)) :
    Sound n r h T := by
  induction T with
  | tip S F =>
    intro x hx b hb
    rw [grid] at hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨fun _ _ => rfl,(same_cost hf ht hb).symm⟩
  | join S L R hl hr =>
    intro x hx b hb
    rw [grid] at hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    have hu := hf.restrict (show terms L ⊆ terms (join S L R) from subset_union_left)
    have hv := hf.restrict (show terms R ⊆ terms (join S L R) from subset_union_right)
    have ha : Equal (Sieve.alphabet r h) S a b := hb
    obtain ⟨hu₁,hu₂⟩ := child ht.1 hu (hl ht.1 hu) ha
    obtain ⟨hv₁,hv₂⟩ := child ht.2.1 hv (hr ht.2.1 hv) ha
    constructor
    · intro i hi
      rw [back,merge,ite_eq_left (show i ∈ S from hi)]
    rw [back]
    exact (merged ht _ b _ _ hu₁ hv₁).trans (congrArg₂ (· + ·) hu₂ hv₂)

def labels (n : I → ℕ) (r h : ℕ) (T : Tree I) :=
  let x := chosen n r h T
  back n r h T x x.1

theorem attained (ht : Valid T) (hf : Fits n (Sieve.alphabet r h) (terms T)) :
    sumOn n (labels n r h T) (terms T) = (chosen n r h T).2 :=
  (sound ht hf _ (maximal ht hf (fun _ => 0)).1 _ (Equal.refl _ _ _)).2

end
end Frontier.Bags
