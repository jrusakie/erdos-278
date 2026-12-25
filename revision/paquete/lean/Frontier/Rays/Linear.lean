import Frontier.Rays.Ratio
import Frontier.Tariff.Columns

/-! The merge and every parent price are linear in the left input. -/
namespace Frontier.Rays
open Finset
open scoped Classical
noncomputable section
open Separation Menu
variable {d e p q D : ℕ} {u v z : Vector} {U W : Set Vector} {L R : Finset Vector}

def scale (k : ℕ) (u : Vector) : Vector := fun x => k*u x

theorem hz {J : Type*} {N : (J → ℕ) → ℕ} (h : Rate N) (k : ℕ) (x : J → ℕ) :
    N (fun i => k*x i) = k*N x := by
  have he := h k 0 x x
  unfold mix at he
  simpa using he

theorem cost (d : ℕ) (φ : Ink) (T : Test) : Rate (fun u => response d u φ T) := by
  intro m n x y
  dsimp only [response]
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split <;> simp [mix]

theorem total (d : ℕ) (φ : Ink) (k : ℕ) (T : ℕ → Test) :
    Rate (fun u => invoice d u φ k T) := by
  intro m n x y
  dsimp only [invoice]
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => cost d φ (T i) m n x y

theorem joint (p q d : ℕ) (v : Vector) (i : ℕ) :
    Rate (fun u => combine p q d u v i) := by
  intro m n x y
  dsimp only [combine,project]
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split
  · unfold mix
    ring
  simp

theorem before (p q d : ℕ) (v : Vector) {N : Vector → ℕ} (h : Rate N) :
    Rate (fun u => N (combine p q d u v)) := by
  intro m n x y
  dsimp only
  rw [← h]
  exact congrArg N (funext fun i => joint p q d v i m n x y)

theorem scale_joint (p q d k : ℕ) (u v : Vector) :
    combine p q d (scale k u) v = scale k (combine p q d u v) :=
  funext fun i => hz (joint p q d v i) k u

theorem scale_price (d k : ℕ) (u : Vector) (φ : Ink) (m : ℕ) (T : ℕ → Test) :
    invoice d (scale k u) φ m T = k*invoice d u φ m T := hz (total d φ m T) k u

theorem product (m n : ℕ) (u : Vector) : scale m (scale n u) = scale (m*n) u :=
  funext fun _ => (Nat.mul_assoc _ _ _).symm

theorem inject (hD : 0 < D) : Function.Injective (scale D) :=
  fun _ _ he => funext fun x => Nat.eq_of_mul_eq_mul_left hD (congrFun he x)

end
end Frontier.Rays
