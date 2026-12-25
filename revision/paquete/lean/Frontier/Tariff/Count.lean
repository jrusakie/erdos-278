import Frontier.Tariff.Dual

/-! Any actual placement of the opposite block supplies integral
test prices with exactly the required loads. -/
namespace Frontier.Tariff
open Finset Separation Menu
open scoped Classical
noncomputable section
open _root_.Frontier.Alternative
variable {d k p q : ℕ} {u v z : Vector} {L R : Finset Vector}
variable {I : Type*} {n : I → ℕ} {s t : Finset I} {x : ℕ}

theorem count (hd : 0 < d) {m : ℕ} (T : ℕ → Test) (hT : ∀ z < m, Legal d (T z)) :
    ∃ w : Pattern d → ℕ, (∑ j, w j) = m ∧
      ∀ u φ, dot w (column d u φ) = invoice d u φ m T := by
  let a : Fin m → Pattern d := fun i =>
    ⟨T i.val,(mem_catalogue hd).mpr (hT i.val i.isLt)⟩
  let w : Pattern d → ℕ := fun t => (univ.filter fun i => a i = t).card
  refine ⟨w,?_,?_⟩
  · have hh := sum_fiberwise (univ : Finset (Fin m)) a (fun _ => (1:ℕ))
    simpa [w] using hh
  intro u φ
  unfold invoice
  rw [← Fin.sum_univ_eq_sum_range, ← sum_fiberwise univ a]
  apply sum_congr rfl
  intro t _
  conv_lhs => unfold w; rw [← smul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro i hi
  rw [← (mem_filter.mp hi).2]
  rfl

theorem read (hd : 0 < d) (t : Finset I) (q : ℕ) (u : Vector) (n b : I → ℕ) :
    observe n t q (fun x => u (x % d)) b =
      ∑ x ∈ range d, u x * project q d (free n t b) x := by
  refine Eq.trans ?_ ((scalar_dot hd q u (free n t b)).symm.trans ?_)
  · unfold observe free
    exact sum_congr rfl fun x _ => by split <;> simp
  exact sum_congr rfl fun x hx => by rw [Nat.mod_eq_of_lt (mem_range.mp hx)]

def token (x : ℕ) : Vector := fun i => if x = i then 1 else 0

theorem token_cost (hx : x < d) (v : Vector) :
    (∑ i ∈ range d, token x i * v i) = v x := by
  simp [token,ite_mul,mem_range.mpr hx]

theorem token_test (hx : x < d) (t : Pattern d) :
    column d (token x) Prod.snd t = if Miss t.val Prod.snd x then 1 else 0 := by
  unfold column response
  rw [sum_eq_single_of_mem x (mem_range.mpr hx)]
  · simp [token]
  intro y _ h
  simp [token,Ne.symm h]

def lift (w : Pattern d → ℕ) : Pattern d → ℝ := fun t => w t

theorem collect {w : Pattern d → ℕ} (hw : (∑ j, w j) = k)
    (h : ∀ u, dot w (column d u Prod.snd) = ∑ x ∈ range d, u x * v x) :
    Calibrated k v (lift w) := by
  refine ⟨fun _ => Nat.cast_nonneg _,by simp [lift,← hw],?_⟩
  intro x hx
  have hc := (h (token x)).trans (token_cost hx v)
  rw [← hc]
  simp only [load,lift,dot,Nat.cast_sum,token_test hx,Nat.cast_ite,
    Nat.cast_zero,mul_ite,mul_one,mul_zero]

end
end Frontier.Tariff
