import Frontier.Rigid

/-! Tie breaking by integral test prices. No bound on the number of
columns is needed, only a bound on each entry. -/
namespace Frontier.Menu
open Finset Relabel Separation
open scoped Classical
noncomputable section
variable {J : Type*}

theorem radix (s : Finset J) (B : ℕ) :
    ∃ c : J → ℕ, ∀ f g : J → ℕ, (∀ j, f j ≤ B) → (∀ j, g j ≤ B) →
      (∑ j ∈ s, c j * f j) = ∑ j ∈ s, c j * g j → ∀ j ∈ s, f j = g j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert x s hx ih =>
    obtain ⟨c,hc⟩ := ih
    let a := fun j => if j = x then 1 else (B+1)*c j
    have he (f : J → ℕ) :
        (∑ j ∈ insert x s, a j*f j) = f x + (B+1)*∑ j ∈ s, c j*f j := by
      rw [sum_insert hx,show a x = 1 from ite_eq_left rfl,one_mul,mul_sum]
      congr 1
      apply sum_congr rfl
      intro j hj
      rw [show a j = (B+1)*c j from ite_eq_right (by rintro rfl; contradiction),mul_assoc]
    refine ⟨a,?_⟩
    intro f g hf hg h
    rw [he,he] at h
    have hh := congrArg (· % (B+1)) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_succ_iff.mpr (hf x)),
      Nat.mod_eq_of_lt (Nat.lt_succ_iff.mpr (hg x))] at hh
    rw [hh] at h
    have h' := hc f g hf hg (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos B) (Nat.add_left_cancel h))
    rw [forall_mem_insert]
    exact ⟨hh,h'⟩

variable [Fintype J]

theorem generic (B : ℕ) (w : J → ℕ) :
    ∃ W : J → ℕ,
      (∀ f g, (∀ j, f j ≤ B) → dot w f < dot w g → dot W f < dot W g) ∧
      (∀ f g, (∀ j, f j ≤ B) → (∀ j, g j ≤ B) → dot W f = dot W g → f = g) := by
  obtain ⟨c,hc⟩ := radix (univ : Finset J) B
  let L := dot c (fun _ => B) + 1
  let W := fun j => L*w j + c j
  have he (f : J → ℕ) : dot W f = L * dot w f + dot c f := by
    simp only [Separation.dot,W,add_mul,mul_sum,sum_add_distrib,mul_assoc]
  have hlt (f g : J → ℕ) (hf : ∀ j, f j ≤ B) (h : dot w f < dot w g) :
      dot W f < dot W g := by
    have hl : dot c f < L := Nat.lt_succ_of_le (sum_le_sum
      (fun j _ => Nat.mul_le_mul_left (c j) (hf j)))
    have hh := Nat.mul_le_mul_left L (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hh
    rw [he,he]
    omega
  refine ⟨W,hlt,?_⟩
  intro f g hf hg h
  have hw : dot w f = dot w g := le_antisymm
    (not_lt.mp fun ht => (hlt _ _ hg ht).ne h.symm) (not_lt.mp fun ht => (hlt _ _ hf ht).ne h)
  rw [he,he,hw] at h
  exact funext fun j => hc _ _ hf hg (Nat.add_left_cancel h) j (mem_univ _)

end
end Frontier.Menu
