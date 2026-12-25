import Frontier.Menu.Generic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A group of new rows can be assigned arbitrarily. Near the target
the old loads determine the assignment even across two different scales. -/
namespace Frontier.Balance
open Finset
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] {K S T μ : ℝ} {r t z y : J → ℝ} {f g : J → J}

def pack (f : J → J) (r : J → ℝ) (i : J) : ℝ :=
  ∑ j ∈ univ.filter (fun j => f j = i), r j

def Near (K S : ℝ) (z : J → ℝ) := ∀ i, |z i| ≤ K*S

structure Frame (K S : ℝ) (r : J → ℝ) : Prop where
  pos : 0 < S
  small : ∀ f i, |pack f r i| ≤ K*S/4
  apart : ∀ f g, (∀ i, |pack f r i - pack g r i| ≤ S) → f = g

structure Ratio (K μ : ℝ) : Prop where
  pos : 0 < μ
  bound : μ ≤ 1/2
  large : 1 ≤ K
  tiny : 4*K*μ ≤ 1

def Moves (r t z y : J → ℝ) (f : J → J) :=
  ∀ i, y i = z i - pack f r i + pack f t i

theorem read (ht : Frame K T t) (h : Moves r t z y f) (hy : Near K T y) (i : J) :
    |z i - pack f r i| ≤ 2*K*T := by
  have hh := abs_le.mp (ht.small f i)
  have he := abs_le.mp (hy i)
  rw [h i] at he
  rw [abs_le]
  constructor <;> linarith

theorem before (hr : Frame K S r) (ht : Frame K T t) (hk : 0 ≤ K) (hs : T ≤ S/2)
    (h : Moves r t z y f) (hy : Near K T y) : Near K S z := by
  intro i
  have hx := abs_le.mp (ht.small f i)
  have hh := abs_le.mp (hr.small f i)
  have he := abs_le.mp (hy i)
  rw [h i] at he
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left hs hk]

theorem determine (hr : Frame K S r)
    (h : ∀ i, |z i - pack f r i| ≤ S/2) (h' : ∀ i, |z i - pack g r i| ≤ S/2) :
    f = g := by
  apply hr.apart
  intro i
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (h i),abs_le.mp (h' i)]

theorem short (hp : Ratio K μ) (hr : Frame K S r) (ht : Frame K T t)
    (hs : T ≤ μ*S) (h : Moves r t z y f) (hy : Near K T y) :
    ∀ i, |z i - pack f r i| ≤ S/2 := by
  intro i
  refine (read ht h hy i).trans ?_
  have hk : 0 ≤ K := by linarith [hp.large]
  linarith [mul_le_mul_of_nonneg_left hs hk,mul_le_mul_of_nonneg_right hp.tiny hr.pos.le]

theorem unique (hp : Ratio K μ) (hr : Frame K S r) (ht : Frame K T t)
    (hs : T ≤ μ*S) (h : Moves r t z y f) (hy : Near K T y)
    {w : J → ℝ} (h' : Moves r t z w g) (hw : Near K T w) : y = w := by
  have he := determine hr (short hp hr ht hs h hy) (short hp hr ht hs h' hw)
  subst g
  exact funext fun i => (h i).trans (h' i).symm

end
end Frontier.Balance
