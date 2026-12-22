import Erdos278.Monotone
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting prescribed nonempty intersections

A family F of subfamilies produces, in each coordinate j, a graph of
forced equalities. Its vertices are the indices of cylinders, including
isolated vertices. A map out of the quotient freely labels its components.
-/

noncomputable section
open scoped Classical
open Finset
namespace Erdos278
variable {I J : Type*} {D : J → Type*}
local notation "Ω" => Word D

def meets (S : I → Finset J) (a : I → Ω) (T : Finset I) : Prop :=
  ∃ x : Ω, ∀ i ∈ T, x ∈ cylinder (S i) (a i)

def forcesEquality (S : I → Finset J) (F : Finset (Finset I)) (j : J) (i k : I) : Prop :=
  ∃ T ∈ F, i ∈ T ∧ k ∈ T ∧ j ∈ S i ∧ j ∈ S k

def components (S : I → Finset J) (F : Finset (Finset I)) (j : J) : ℕ :=
  Nat.card (Quot (forcesEquality S F j))

def allowed (S : I → Finset J) (F : Finset (Finset I)) (a : I → Ω) : Prop :=
  ∀ T ∈ F, meets S a T

theorem agree_of_allowed {S : I → Finset J} {F : Finset (Finset I)}
    {a : I → Ω} (ha : allowed S F a) (j : J) (i k : I)
    (h : forcesEquality S F j i k) : a i j = a k j := by
  obtain ⟨T, hT, hi, hk, hji, hjk⟩ := h
  obtain ⟨x, hx⟩ := ha T hT
  exact ((hx i hi) j hji).symm.trans ((hx k hk) j hjk)

theorem allowed_of_agree [∀ j, Nonempty (D j)] {S : I → Finset J}
    {F : Finset (Finset I)} {a : I → Ω}
    (h : ∀ j i k, forcesEquality S F j i k → a i j = a k j) :
    allowed S F a := by
  intro T hT
  let x : Ω := fun j =>
    if h' : ∃ i ∈ T, j ∈ S i then a h'.choose j else Classical.arbitrary (D j)
  refine ⟨x, ?_⟩
  intro i hi j hj
  have he : ∃ k ∈ T, j ∈ S k := ⟨i, hi, hj⟩
  dsimp only [x]
  rw [dite_eq_left he]
  exact h j _ _ ⟨T, hT, he.choose_spec.1, hi, he.choose_spec.2, hj⟩

def labelEquiv [∀ j, Nonempty (D j)] (S : I → Finset J) (F : Finset (Finset I)) :
    {a : I → Ω // allowed S F a} ≃ (∀ j, Quot (forcesEquality S F j) → D j) where
  toFun a j := Quot.lift (fun i => a.val i j) (agree_of_allowed a.property j)
  invFun v := ⟨fun i j => v j (Quot.mk _ i), allowed_of_agree (by
    intro j i k h
    exact congrArg (v j) (Quot.sound h))⟩
  left_inv _ := rfl
  right_inv v := by
    funext j q
    induction q using Quot.ind with
    | mk i => rfl

variable [Fintype J]

/-- Number of lists of full words, including their unused letters. -/
def choices (S : I → Finset J) (d : J → ℕ) (F : Finset (Finset I)) : ℕ :=
  ∏ j, (d j) ^ components S F j

theorem count_allowed [Fintype I] [∀ j, Nonempty (D j)] [∀ j, Fintype (D j)]
    (S : I → Finset J) (F : Finset (Finset I)) :
    Fintype.card {a : I → Ω // allowed S F a} =
      choices S (fun j => Fintype.card (D j)) F := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (labelEquiv S F), Nat.card_pi]
  unfold choices
  apply prod_congr rfl
  intro j _
  let : Finite (Quot (forcesEquality S F j)) :=
    Finite.of_surjective _ Quot.mk_surjective
  rw [Nat.card_fun, Nat.card_eq_fintype_card]
  rfl

end Erdos278
