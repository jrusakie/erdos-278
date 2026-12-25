import Frontier.Abundant.Deficit

/-! The largest short private factor is the unique weak row.
All the others pass the anchor test at once. -/
namespace Frontier.Abundant
open Finset Orbit Anchor
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
variable {H : Finset I} {D : Finset ℕ} {M : ℕ}
theorem margin {u v : ℕ} (hu : 0 < u) (hv : u < v) (hw : v ≤ M)
    (h : ∀ i ∈ H, H.card * M^2 < r i) :
    (u-1) * (v * plain r H) < u * ((v-1) * Anchor.marked r H) := by
  have hh : u * (v-1) ≤ M^2 := by
    rw [sq]
    exact Nat.mul_le_mul (hv.le.trans hw) ((Nat.sub_le _ _).trans hw)
  have he := (Nat.mul_le_mul_right _ hh).trans_lt (small_loss h)
  rw [Nat.mul_sub (u * (v-1))] at he
  have ht : (u-1) * v + 1 ≤ u * (v-1) := by
    have hh := Nat.mul_le_mul_right v (show 1 ≤ u from hu)
    have hv' := Nat.mul_le_mul_left u (show 1 ≤ v from le_trans hu hv.le)
    rw [Nat.sub_mul,Nat.mul_sub,one_mul,mul_one]
    rw [one_mul] at hh
    rw [mul_one] at hv'
    omega
  have hf := Nat.mul_le_mul_right (plain r H) ht
  rw [Nat.add_mul,one_mul] at hf
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  omega

theorem dominates (hp : Private n s d) (hj : j ∈ s)
    (hw : i ∉ H) (hij : rest n d j < rest n d i) (hi : rest n d i ≤ M)
    (h : ∀ k ∈ H, H.card * M^2 < rest n d k) :
    Strong (rest n d) (insert i H) j := by
  rw [Strong,prod_insert hw,prod_insert hw]
  exact margin (Nat.zero_lt_of_lt (hp.large j hj)) hij hi h

end
end Frontier.Abundant
