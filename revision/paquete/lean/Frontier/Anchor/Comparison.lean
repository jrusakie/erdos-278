import Frontier.Orbit.Factors

/-! A loss to a single anchor is larger than the largest possible
joint loss to a whole family. Compare two products without division. -/
namespace Frontier.Anchor
open Finset Orbit
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
def Strong (r : I → ℕ) (B : Finset I) (j : I) :=
  (r j - 1) * (∏ k ∈ B, r k) < r j * (∏ k ∈ B, (r k - 1))

theorem compare (hB : B ⊆ s) (hj : j ∈ s) (ho : j ∉ B) (h : Strong r B j)
    (hx : x j = r j - 1) (hy : y j = r j)
    (h₁ : ∀ k ∈ B, x k ≤ r k) (h₂ : ∀ k ∈ B, r k - 1 ≤ y k)
    (h₃ : ∀ k ∈ s, k ∉ B → k ≠ j → x k ≤ y k) (hp : ∀ k ∈ s, 0 < y k) :
    (∏ k ∈ s, x k) < ∏ k ∈ s, y k := by
  let T := (s \ B).erase j
  have ht := mem_sdiff.mpr ⟨hj,ho⟩
  have hl (f : I → ℕ) : (∏ k ∈ s, f k) =
      (f j * ∏ k ∈ B, f k) * ∏ k ∈ T, f k := by
    rw [← prod_sdiff hB,← mul_prod_erase _ f ht]
    unfold T
    ac_rfl
  have hxy : (∏ k ∈ T, x k) ≤ ∏ k ∈ T, y k := by
    apply prod_le_prod
    intro k hk
    obtain ⟨hk',hk''⟩ := mem_erase.mp hk
    exact h₃ k (mem_sdiff.mp hk'').1 (mem_sdiff.mp hk'').2 hk'
  have ht' : 0 < ∏ k ∈ T, y k :=
    prod_pos fun k hk => hp _ (mem_sdiff.mp (mem_erase.mp hk).2).1
  rw [hl,hl,hx,hy]
  refine (Nat.mul_le_mul_left _ hxy).trans_lt (Nat.mul_lt_mul_of_pos_right ?_ ht')
  exact (Nat.mul_le_mul_left _ (prod_le_prod h₁)).trans_lt
    (h.trans_le (Nat.mul_le_mul_left _ (prod_le_prod h₂)))

theorem Strong.erase [DecidableEq I] (h : Strong r B j) (i : I) :
    Strong r (B.erase i) j := by
  by_cases hi : i ∈ B
  · unfold Strong at *
    rw [← mul_prod_erase _ r hi,← mul_prod_erase B (fun k => r k - 1) hi,
      mul_left_comm (r j - 1),mul_left_comm (r j)] at h
    exact Nat.lt_of_mul_lt_mul_left (h.trans_le (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  rwa [erase_eq_of_notMem hi]

end
end Frontier.Anchor
