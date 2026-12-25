import Frontier.Tariff.Columns

/-! Two linear programs over real variables. A nonnegative price
charges each cell once per test missing it. -/
namespace Frontier.Tariff
open Finset Separation Menu
open scoped Classical
noncomputable section
open _root_.Frontier.Alternative
variable {d k p q : ℕ} {u v z : Vector} {L R : Finset Vector}

def load (w : Pattern d → ℝ) (x : ℕ) :=
  ∑ t : Pattern d, if Miss t.val Prod.snd x then w t else 0

def Calibrated (k : ℕ) (v : Vector) (w : Pattern d → ℝ) :=
  (∀ t, 0 ≤ w t) ∧ (∑ t, w t) = k ∧ ∀ x < d, load w x = v x

def bill (d : ℕ) (v : Vector) (y : ℕ → ℝ) := ∑ x ∈ range d, (v x : ℝ)*y x

def Guarantee (L : Finset Vector) (w : Pattern d → ℝ) (c : ℝ) :=
  ∀ i : Bid d L, c ≤ price w (bank d L i)

theorem exchange (w : Pattern d → ℝ) (y : ℕ → ℝ) :
    (∑ t : Pattern d, w t * ∑ x ∈ range d, if Miss t.val Prod.snd x then y x else 0) =
    ∑ x ∈ range d, load w x * y x := by
  simp only [load,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun t _ => by split <;> simp

theorem calibrated {w : Pattern d → ℝ} (h : Calibrated k v w) (y : ℕ → ℝ) :
    (∑ t : Pattern d, w t * ∑ x ∈ range d, if Miss t.val Prod.snd x then y x else 0) =
    bill d v y := by
  rw [exchange]
  exact sum_congr rfl fun x hx => congrArg (· * y x) (h.2.2 x (mem_range.mp hx))

theorem load_bound {w : Pattern d → ℝ} {y : ℕ → ℝ} {a : Bid d L → ℝ} {c : ℝ}
    (hw : ∀ t, 0 ≤ w t) (hx : ∀ x < d, load w x ≤ v x)
    (hc : Guarantee L w c) (hy : feasible d L y a) :
    c ≤ bill d v y := by
  calc
    c = ∑ i, a i*c := by rw [← sum_mul,hy.2.2.1,one_mul]
    _ ≤ ∑ i, a i*price w (bank d L i) := sum_le_sum
      (fun i _ => mul_le_mul_of_nonneg_left (hc i) (hy.2.1 i))
    _ = ∑ t : Pattern d, w t * ∑ i, a i*bank d L i t := by
      simp only [price,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun t _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ ≤ ∑ t : Pattern d, w t * ∑ x ∈ range d, if Miss t.val Prod.snd x then y x else 0 :=
      sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hy.2.2.2 t) (hw t)
    _ = ∑ x ∈ range d, load w x * y x := exchange w y
    _ ≤ bill d v y := sum_le_sum fun x hi =>
      mul_le_mul_of_nonneg_right (hx x (mem_range.mp hi)) (hy.1 x (mem_range.mp hi))

theorem weak {w : Pattern d → ℝ} {a : Bid d L → ℝ} {y : ℕ → ℝ} {c : ℝ}
    (hw : Calibrated k v w) (hc : Guarantee L w c) (hy : feasible d L y a) :
    c ≤ bill d v y :=
  load_bound hw.1 (fun x hx => (hw.2.2 x hx).le) hc hy

theorem cost_nat (d : ℕ) (u v : Vector) :
    bill d v (fun x => u x) = (∑ x ∈ range d, u x * v x : ℕ) := by
  simp only [bill,Nat.cast_sum,Nat.cast_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

end
end Frontier.Tariff
