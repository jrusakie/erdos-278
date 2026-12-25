import Frontier.Rays.Transfer

/-! Generators for any finite system. Their count depends only on
the numbers of variables and constraints, independently of the size
of coefficients. -/
namespace Frontier.Rays
open Finset
open scoped Classical
noncomputable section
variable {J : Type*} {s : Finset (J → ℕ)} {f g : (J → ℕ) → ℤ} {x : J → ℕ}
variable {K : Type*} {D : K → (J → ℕ) → ℤ}

def steps (D : K → (J → ℕ) → ℤ) : List K → Finset (J → ℕ) → Finset (J → ℕ)
  | [], s => s
  | j :: l, s => steps D l (cut (D j) s)

def cap : ℕ → ℕ → ℕ
  | 0, m => m
  | n+1, m => cap n (m + m*m)

theorem bound (D : K → (J → ℕ) → ℤ) (l : List K) {m : ℕ} (h : s.card ≤ m) :
    (steps D l s).card ≤ cap l.length m := by
  induction l generalizing s m with
  | nil => exact h
  | cons j l ih =>
    rw [steps,List.length_cons,cap]
    exact ih ((size s _).trans (Nat.add_le_add h (Nat.mul_le_mul h h)))

theorem maintains (hf : Form f) (h : ∀ i ∈ s, f i ≤ 0) (D : K → (J → ℕ) → ℤ)
    (l : List K) : ∀ i ∈ steps D l s, f i ≤ 0 := by
  induction l generalizing s with
  | nil => exact h
  | cons j l ih => exact ih (fun _ hx => keep hf h hx)

theorem obeys (hD : ∀ j, Form (D j)) (l : List K) (h : x ∈ steps D l s) :
    ∀ j ∈ l, D j x ≤ 0 := by
  induction l generalizing s with
  | nil => simp
  | cons k l ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hm
    · exact maintains (hD _) (fun _ hx => obey (hD _) hx) D l _ h
    exact ih h _ hm

theorem passes (hD : ∀ j, Form (D j)) (h : Models x s) (l : List K)
    (hx : ∀ j ∈ l, D j x ≤ 0) : Models x (steps D l s) := by
  induction l generalizing s with
  | nil => exact h
  | cons j l ih =>
    exact ih (transfer (hD j) h (hx j (by simp)))
      (fun i hi => hx i (List.mem_cons_of_mem _ hi))

variable [Fintype J]

def axis (j : J) : J → ℕ := fun i => if i = j then 1 else 0
def axes (J : Type*) [Fintype J] := (univ : Finset J).image axis

theorem origin (x : J → ℕ) : Models x (axes J) := by
  intro g hg h
  have hh (S : Finset J) : 0 ≤ g (fun i => if i ∈ S then x i else 0) := by
    induction S using Finset.induction_on with
    | empty =>
      have he := hg 0 0 x x
      unfold mix at he
      simp at he
      simp [he]
    | @insert j S hj ih =>
      have he : (fun i => if i ∈ insert j S then x i else 0) =
          mix (x j) 1 (axis j) (fun i => if i ∈ S then x i else 0) := by
        funext i
        by_cases hi : i = j
        · subst i
          simp [mix,axis,hj]
        simp [mix,axis,hi]
      rw [he,hg,Int.natCast_one,one_mul]
      exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (h _ (mem_image_of_mem axis (mem_univ j)))) ih
  simpa using hh univ

end
end Frontier.Rays
