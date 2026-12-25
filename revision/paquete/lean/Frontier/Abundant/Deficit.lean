import Frontier.Abundant.Decode

/-! An integer union bound keeps all comparisons of long rows
within the prescribed gap between consecutive short weights. -/
namespace Frontier.Abundant
open Finset Orbit Anchor
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
variable {H : Finset I} {D : Finset ℕ} {M : ℕ}
theorem rebate_le (r : I → ℕ) (H : Finset I) : Anchor.marked r H ≤ plain r H :=
  prod_le_prod fun _ _ => Nat.sub_le _ _

theorem union_bound {R : ℕ} (h : ∀ i ∈ H, R ≤ r i) :
    R * plain r H ≤ R * Anchor.marked r H + H.card * plain r H := by
  induction H using Finset.induction_on with
  | empty => simp [plain,Anchor.marked]
  | @insert i H hi ih =>
    have hh := ih (fun j hj => h j (mem_insert_of_mem hj))
    have hr := h i (mem_insert_self _ _)
    have hm : R * Anchor.marked r H ≤ r i * plain r H :=
      Nat.mul_le_mul hr (rebate_le r H)
    have hw : R * Anchor.marked r H * r i ≤
        R * ((r i-1) * Anchor.marked r H) + r i * plain r H := by
      calc
        _ ≤ R * Anchor.marked r H * (r i-1+1) :=
          Nat.mul_le_mul_left _ (by omega)
        _ = R * ((r i-1) * Anchor.marked r H) + R * Anchor.marked r H := by
          rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc,mul_comm (Anchor.marked r H)]
        _ ≤ _ := Nat.add_le_add_left hm _
    have hf : plain r (insert i H) = r i * plain r H := prod_insert hi
    have hg : Anchor.marked r (insert i H) = (r i-1) * Anchor.marked r H := prod_insert hi
    rw [hf,hg,card_insert_of_notMem hi,Nat.add_mul,one_mul]
    have he := Nat.mul_le_mul_right (r i) hh
    rw [Nat.add_mul, Nat.mul_assoc R (plain r H),mul_comm (plain r H),
      Nat.mul_assoc H.card,mul_comm (plain r H)] at he
    omega

theorem small_loss (h : ∀ i ∈ H, H.card * M^2 < r i) :
    M^2 * (plain r H - Anchor.marked r H) < plain r H := by
  let R := H.card * M^2 + 1
  have hh : R * (plain r H - Anchor.marked r H) ≤ H.card * plain r H := by
    rw [Nat.mul_sub]
    have := union_bound (H := H) (r := r) (R := R) h
    omega
  have hp : 0 < plain r H := prod_pos fun i hi => Nat.zero_lt_of_lt (h i hi)
  have he := Nat.mul_le_mul_left (M^2) hh
  rw [mul_left_comm,mul_left_comm (M^2) H.card] at he
  refine Nat.lt_of_mul_lt_mul_left (he.trans_lt ?_)
  unfold R
  rw [Nat.add_mul,one_mul,Nat.mul_assoc]
  omega

end
end Frontier.Abundant
