import Frontier.Paths.Ask

/-! Any comparison between the uniform pattern and the path test
(in implication order) gives the same numerical answer at a join. -/
namespace Frontier.Paths
open Finset Peel Conflict
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c x y : I → ℕ} {S T U V W : Finset I}
variable {E F H K : Edges I} {i j k u v : I} {d e f : ℕ}
open Bags Sieve
open Frontier.Bags.Tree
variable [Fintype I] {D : Bags.Tree I} {r h q : ℕ} {𝒞 : Finset (Finset I)}

abbrev Rule (I : Type*) :=
  (I → ℕ) → Edges I → Finset I → (I → ℕ) → (I → ℕ) → Prop

def Admissible (R : Rule I) :=
  ∀ (n : I → ℕ) (E : Edges I) (S : Finset I) (a b : I → ℕ),
    (∀ q, Covers n E (fun _ => q) → Equal q S a b → R n E S a b) ∧
    (R n E S a b → Test n E S a b)

def byKey : Rule I := fun n E S a b => key n E S a = key n E S b
def byRow : Rule I := fun n E S a b => Orbit.Same (periodAt n E) S a b

theorem admissible_key : Admissible (byKey (I:=I)) := by
  intro n E S a b
  exact ⟨fun _ hq hh => equal_key.mpr (controls hq hh),equal_key.mp⟩

theorem admissible_row : Admissible (byRow (I:=I)) := by
  intro n E S a b
  refine ⟨?_,controls (covered n E)⟩
  intro q hq h i hi j hj d hd he
  exact h i hi j hj d (hd.trans (least hq i)) (he.trans (least hq j))

def lookup (R : Rule I) (n : I → ℕ) (E : Edges I) (S : Finset I) (a : I → ℕ)
    (C : List (Item I)) :=
  Bags.best (C.filter fun x => decide (R n E S a x.1))

variable {R : Rule I} {C : List (Item I)} {z : Item I}

omit [Fintype I] in
theorem seen (hz : z ∈ C) (he : R n E S a z.1) :
    let y := lookup R n E S a C
    y ∈ C ∧ R n E S a y.1 ∧ z.2 ≤ y.2 := by
  let f := fun y : Item I => decide (R n E S a y.1)
  have hh : z ∈ C.filter f := List.mem_filter.mpr ⟨hz,decide_eq_true he⟩
  have hm : Bags.best (C.filter f) ∈ C.filter f ∧ z.2 ≤ (Bags.best (C.filter f)).2 := by
    cases hv : C.filter f with
    | nil => exact (List.not_mem_nil (hv ▸ hh)).elim
    | cons y l =>
      rw [hv] at hh
      obtain ⟨hu,ht⟩ := Compact.scan Prod.snd l y
      exact ⟨hu,ht z hh⟩
  obtain ⟨hu,hg⟩ := List.mem_filter.mp hm.1
  exact ⟨hu,of_decide_eq_true hg,hm.2⟩

theorem lookup_eq (hn : ∀ i, 0 < n i) (hr : Admissible R)
    (ht : Valid D) (hf : Fits n (Sieve.alphabet r h) (terms D)) (hs : S ⊆ bag D)
    (a : I → ℕ) :
    (lookup R n (comparisons (terms D)) S a (Bags.grid n r h D)).2 = price n r h D S a := by
  have he := inter_eq_left.mpr hs
  have hc := Bags.query (Bags.complete ht hf) (Equal.refl _ S a)
  rw [he] at hc
  have hh := hr n (comparisons (terms D)) S a
  obtain ⟨hz,hR,hl⟩ := seen hc.1 ((hh _).1 _ (relevant hf) hc.2.1)
  let z := lookup R n (comparisons (terms D)) S a (Bags.grid n r h D)
  refine le_antisymm ?_ hl
  obtain ⟨hp,hu⟩ := Bags.sound ht hf z hz z.1 (Equal.refl _ _ _)
  have hk : Test n (comparisons (terms D)) S a z.1 := (hh _).2 hR
  obtain ⟨y,hy,hg⟩ := hk.symm.swap hn (fun i hi => hp i (hs hi))
  have hv := (constrained ht hf hs a).2.2 y hy
  rw [price_eq hg,hu] at hv
  exact hv

end
end Frontier.Paths
