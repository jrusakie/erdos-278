import Frontier.Rays.Linear
import Frontier.Relax.Box

/-! A ray has one coordinate for each response and one for each
cell. Its height records total response multiplicity. -/
namespace Frontier.Rays
open Finset
open scoped Classical
noncomputable section
open Separation Menu
variable {d e p q D : ℕ} {u v z : Vector} {U W : Set Vector} {L R : Finset Vector}
open Tariff
abbrev Index (e : ℕ) (L : Finset Vector) := Bid e L ⊕ Fin e
abbrev Ray (e : ℕ) (L : Finset Vector) := Index e L → ℕ
variable {x : Ray e L}

def height (x : Ray e L) := ∑ i : Bid e L, x (.inl i)
def cells (x : Ray e L) : Vector :=
  fun i => if h : i < e then x (.inr ⟨i,h⟩) else 0
def sumCost (j : Pattern e) (x : Ray e L) := ∑ i, x (.inl i) * bank e L i j
def demand (j : Pattern e) (x : Ray e L) : ℤ :=
  (sumCost j x : ℤ) - column e (cells x) Prod.snd j
def fill (r : Bid e L → ℕ) (u : Vector) : Ray e L :=
  Sum.elim r (fun i => (∑ j, r j)*u i.val)

theorem trimmed (x : Ray e L) : Relax.Trim e (cells x) :=
  fun _ h => dite_eq_right h

theorem filled (r : Bid e L → ℕ) (hu : Relax.Trim e u) :
    cells (fill r u) = scale (∑ j, r j) u := by
  funext i
  by_cases hi : i < e
  · rw [cells,dite_eq_left hi]
    rfl
  simp [cells,hi,scale,hu i hi]

theorem height_linear (e : ℕ) (L : Finset Vector) :
    Rate (height (e:=e) (L:=L)) := by
  intro m n x y
  simp only [height,mix,sum_add_distrib,← mul_sum]

theorem cells_linear {F : Vector → ℕ} (h : Rate F) (e : ℕ) (L : Finset Vector) :
    Rate (fun x : Ray e L => F (cells x)) := by
  intro m n x y
  dsimp only
  rw [← h]
  exact congrArg F (funext fun i => by by_cases hi : i < e <;> simp [mix,cells,hi])

theorem sum_linear (j : Pattern e) : Rate (sumCost (L:=L) j) := by
  intro m n x y
  rw [sumCost,sumCost,sumCost,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by simp [mix,add_mul,mul_assoc]

theorem demands (j : Pattern e) : Form (demand (L:=L) j) := by
  intro m n x y
  have hh : Rate (fun x : Ray e L => column e (cells x) Prod.snd j) :=
    cells_linear (cost _ _ _) e L
  have hx := hh m n x y
  dsimp only at hx
  rw [demand,demand,demand,sum_linear,hx]
  push_cast
  ring

theorem satisfied {r : Bid e L → ℕ} (hu : Relax.Trim e u)
    (hr : Alternative.Mix (bank e L) (column e u Prod.snd) r) (j : Pattern e) :
    demand j (fill r u) ≤ 0 := by
  rw [demand,sub_nonpos,filled r hu,Int.ofNat_le]
  have hh : column e (scale (∑ i, r i) u) Prod.snd j =
      (∑ i, r i)*column e u Prod.snd j := hz (cost e Prod.snd _) _ u
  rw [hh]
  exact hr.2 j

end
end Frontier.Rays
