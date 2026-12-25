import Frontier.Anchor.Comparison

/-! If several letters are free, compare the product across all
of them. One target is then better on every high slice. -/
namespace Frontier.Anchor
open Finset Orbit
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
def Spread (r : I → ℕ) (B : Finset I) (j : I) (k : ℕ) :=
  (r j - 1)^k * (∏ i ∈ B, r i) < (r j)^k * ∏ i ∈ B, (r i-1)

def users (B : Finset I) (a : I → ℕ) (q w : ℕ) :=
  B.filter (fun i => a i % q = w)

theorem spread_one : Spread r B j 1 ↔ Strong r B j := by simp [Spread,Strong]

theorem distribute {V : Finset ℕ} (a : I → ℕ) (hq : 0 < q)
    (hv : V ⊆ range q) (h : Spread r B j V.card) :
    ∃ w ∈ V, Strong r (users B a q w) j := by
  let F (c : ℕ) (f : I → ℕ) (w : ℕ) :=
    (if w ∈ V then c else 1) * ∏ i ∈ users B a q w, f i
  have he (c : ℕ) (f : I → ℕ) : (∏ w ∈ range q, F c f w) = c^V.card * ∏ i ∈ B, f i := by
    have hm : ∀ i ∈ B, (fun i => a i % q) i ∈ range q :=
      fun _ _ => mem_range.mpr (Nat.mod_lt _ hq)
    have hx : (range q).filter (· ∈ V) = V :=
      by ext i; simp only [mem_filter]; exact and_iff_right_of_imp (fun hi => hv hi)
    unfold F users
    rw [prod_mul_distrib,← prod_filter,hx,prod_const,prod_fiberwise_of_maps_to hm]
  by_contra! hh
  have ht : (∏ w ∈ range q, F (r j) (fun i => r i-1) w) ≤
      ∏ w ∈ range q, F (r j-1) r w := by
    apply prod_le_prod
    intro w _
    by_cases hw : w ∈ V
    · simp only [F,ite_eq_left hw]
      exact le_of_not_gt (hh w hw)
    simp only [F,ite_eq_right hw,one_mul]
    exact prod_le_prod fun i _ => Nat.sub_le _ _
  rw [he,he] at ht
  exact h.not_ge ht

end
end Frontier.Anchor
