import Frontier.Frequency.Checks

/-! Clear the denominators and put all coefficients into one vector.
Feasibility of this system uses only the entries of the menu. -/
namespace Frontier.Frequency
open Finset Menu Rays Tariff Separation
open scoped Classical
noncomputable section
variable {d e f p q D : ℕ} {u v z : Vector} {L R S : Finset Vector}
variable {I : Type*} {n a b : I → ℕ} {s t : Finset I}
theorem possible (hn : ∀ i, 0 < n i) (hd : e ∣ spanOf n s)
    (hl : Basis e (universeOf n s e) L) :
    ∃ (A : Data e L) (r : Matrix e L), Checks A r := by
  obtain ⟨w,r,hw,hr⟩ := normal hn hd hl
  let m := fun i => ∑ j, r i j
  let D := ∏ i, m i
  have hp : 0 < D := prod_pos fun i _ => (hr i).1
  have he (i) : D / m i * m i = D := Nat.div_mul_cancel (dvd_prod_of_mem _ (mem_univ i))
  refine ⟨(D,fun i t => D*w i t),fun i j => D / m i * r i j,hp,?_,?_,?_⟩
  · intro i j
    rw [multiply,hw]
    rfl
  · intro i
    rw [← mul_sum]
    exact he i
  intro i t
  rw [multiply]
  have hx (u : Vector) : column e (scale D u) Prod.snd t = D * column e u Prod.snd t :=
    hz (cost e Prod.snd t.val) D u
  rw [hx]
  simp only [mul_assoc,← mul_sum]
  refine (Nat.mul_le_mul_left _ ((hr i).2 t)).trans_eq ?_
  rw [← mul_assoc,he i]

abbrev Coord (e : ℕ) (L : Finset Vector) :=
  Option (((↥L) × Pattern e) ⊕ (Bid e L × Bid e L))
abbrev Input (e : ℕ) (L : Finset Vector) := Coord e L → ℕ
abbrev Equation (e : ℕ) (L : Finset Vector) := (↥L × Fin e) ⊕ Bid e L
abbrev Constraint (e : ℕ) (L : Finset Vector) :=
  (Equation e L × Bool) ⊕ (Bid e L × Pattern e)

def data (x : Input e L) : Data e L := (x none,fun i t => x (some (.inl (i,t))))
def coeff (x : Input e L) : Matrix e L := fun i j => x (some (.inr (i,j)))

def assign (A : Data e L) (r : Matrix e L) : Input e L
  | none => A.1
  | some (.inl (i,t)) => A.2 i t
  | some (.inr (i,j)) => r i j

theorem assigned (A : Data e L) (r : Matrix e L) :
    data (assign A r) = A ∧ coeff (assign A r) = r := ⟨rfl,rfl⟩

def equal (l : Equation e L) (x : Input e L) : ℤ :=
  match l with
  | .inl (i,j) => (view ((data x).2 i) Prod.snd j.val : ℤ) - ↑(x none * i.val j.val)
  | .inr i => ((∑ j, coeff x i j : ℕ) : ℤ) - ↑(x none)

def row (l : Constraint e L) (x : Input e L) : ℤ :=
  match l with
  | .inl (a,o) => if o then equal a x else -(equal a x)
  | .inr (i,t) => ((∑ j, coeff x i j * bank e L j t : ℕ) : ℤ) -
      ↑(column e (view ((data x).2 i.1) i.2.val) Prod.snd t)

end
end Frontier.Frequency
