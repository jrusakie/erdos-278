import Frontier.Bags.Sparse
import Frontier.Bags.Repaint

/-! Numerical comparison uses only representative labels in
each bag and an integer. It never consults a reconstruction. -/
namespace Frontier.Bags
open Finset Sieve
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c : I → ℕ} {S A B U V : Finset I}
variable {F K : Finset (Finset I)} {i j : I} {d r p q t h w : ℕ}
open Frontier.Bags.Tree
variable {T L R : Tree I} {G : Peel.Edges I}

abbrev Item (I : Type*) := (I → ℕ) × ℤ

def best : List (Item I) → Item I
  | [] => (fun _ => 0,0)
  | y::l => l.foldl (Compact.select Prod.snd) y

def ask (q : ℕ) (S : Finset I) (a : I → ℕ) (C : List (Item I)) :=
  best (C.filter fun x => decide (matchOn q S a x.1))

variable {C : List (Item I)} {x : Item I}

theorem wins (hx : x ∈ C) (he : Equal q S a x.1) :
    ask q S a C ∈ C ∧ Equal q S a (ask q S a C).1 ∧ x.2 ≤ (ask q S a C).2 := by
  let f := fun y : Item I => decide (matchOn q S a y.1)
  have hh : x ∈ C.filter f := List.mem_filter.mpr ⟨hx,decide_eq_true (match_iff.mpr he)⟩
  have hm : best (C.filter f) ∈ C.filter f ∧ x.2 ≤ (best (C.filter f)).2 := by
    cases hv : C.filter f with
    | nil => rw [hv] at hh; exact (List.not_mem_nil hh).elim
    | cons y l =>
      rw [hv] at hh
      obtain ⟨hu,ht⟩ := Compact.scan Prod.snd l y
      exact ⟨hu,ht x hh⟩
  obtain ⟨hu,hg⟩ := List.mem_filter.mp hm.1
  exact ⟨hu,match_iff.mp (of_decide_eq_true hg),hm.2⟩

variable [Fintype I]

def row (S : Finset I) (L R : Tree I) (q : ℕ) (X Y : List (Item I)) (a : I → ℕ) : Item I :=
  (a, (ask q (S ∩ bag L) a X).2 + (ask q (S ∩ bag R) a Y).2)

def grid (n : I → ℕ) (r h : ℕ) : Tree I → List (Item I)
  | tip S F => (generate S r h).map fun a => (a,sumOn n a F)
  | join S L R =>
    let X := grid n r h L
    let Y := grid n r h R
    (generate S r h).map (row S L R (Sieve.alphabet r h) X Y)

def chosen (n : I → ℕ) (r h : ℕ) (T : Tree I) :=
  ask (Sieve.alphabet r h) ∅ (fun _ => 0) (grid n r h T)

theorem exact_length (n : I → ℕ) (r h : ℕ) (T : Tree I) :
    (grid n r h T).length = places (bag T).card r h := by
  cases T <;> simp only [grid,List.length_map,size,bag]

theorem linear_table (n : I → ℕ) (ht : Small w T) :
    (grid n (2*w) (depthBound (Fintype.card I) w) T).length ≤ factor w * (Fintype.card I+1) := by
  rw [exact_length]
  exact linear _ _ (size_bag ht)

end
end Frontier.Bags
