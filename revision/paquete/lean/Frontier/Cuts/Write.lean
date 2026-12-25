import Frontier.Cuts.Shift
import Frontier.Scale.Bits

/-! Explicit bounds on the primes and the binary length of the
construction. Existence for every symmetric adjacency predicate. -/
namespace Frontier.Cuts
open Finset Six Compact Peel
open scoped Classical
noncomputable section

variable {r N B : ℕ} {F : Fin r → Fin r → Prop} {n a b : Fin r → ℕ}
variable {i j k : Fin r} {e : Fin r × Fin r}
variable {q : Fin r × Fin r → ℕ}

def lengthBound (r : ℕ) :=
  r * (floorSize r + digits r + 3 + digits r*(r*r) + 2)

theorem initial (hq : Scale.Supply (floorSize r) q) (i : Fin r) :
    seed F q i ≤ 2^digits r := by
  have hc : (factors F i).card ≤ r*r := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using card_le_univ (factors F i)
  have he : raw F q i ≤ ∏ _e ∈ factors F i, 2^(2*floorSize r) :=
    prod_le_prod fun e _ => hq.upper e
  rw [prod_const,← pow_mul] at he
  rw [seed,digits,pow_succ',mul_comm (r*r+1)]
  exact Nat.mul_le_mul_left _ (he.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (hc.trans (Nat.le_succ _)))))

theorem length (hb : ∀ i, b i ≤ 2^digits r) :
    Scale.bits (shift b) ≤ lengthBound r := by
  have hh : multiplier b ≤ ∏ _e : Fin r × Fin r, 2^digits r :=
    prod_le_prod fun e _ => max_le (by exact Nat.one_le_pow _ _ (by decide))
      ((Nat.sub_le _ _).trans (hb e.1))
  rw [prod_const,card_univ,Fintype.card_prod,Fintype.card_fin,← pow_mul] at hh
  let d := floorSize r + digits r + 3 + digits r*(r*r)
  have he : offset b ≤ 2^d := by
    unfold d
    rw [pow_add,offset]
    exact Nat.mul_le_mul_left _ hh
  have hv : 2^digits r ≤ 2^d := Nat.pow_le_pow_right (by decide) (by unfold d; omega)
  have ho : ∑ i, (Nat.log 2 (shift b i)+1) ≤ ∑ _i : Fin r, (d+2) := by
    apply sum_le_sum
    intro i _
    have ht : shift b i ≤ 2^(d+1) := by
      rw [shift,pow_succ,mul_two]
      exact Nat.add_le_add he ((hb i).trans hv)
    have hu := Nat.log_monotone (b:=2) ht
    rw [Nat.log_pow (by decide)] at hu
    omega
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at ho
  exact ho

theorem construct (hq : Scale.Supply (floorSize r) q) (hf : ∀ i j, F i j → F j i) :
    Model F (shift (seed F q)) (offset (seed F q)) (2^digits r) ∧
    Scale.bits (shift (seed F q)) ≤ lengthBound r := by
  refine ⟨⟨?_,big _,fun i => Nat.le_add_right _ _,fun i => Nat.add_le_add_left (initial hq _) _,
    ?_,?_⟩,length (initial hq)⟩
  · intro i j hh
    exact distinct hq F (Nat.add_left_cancel hh)
  · intro i j he hg
    rw [gcd_shift (distinct hq F) he]
    exact adjacent hq hf he hg
  intro i j he hg
  rw [gcd_shift (distinct hq F) he]
  rcases le_total i j with hi|hi
  · exact far hq (floor_bounds r).2.2 hi hg
  rw [Nat.gcd_comm]
  exact far hq (floor_bounds r).2.2 hi (fun hh => hg (hf _ _ hh))

theorem encode (hf : ∀ i j, F i j → F j i) :
    ∃ n N B, Model F n N B ∧ Scale.bits n ≤ lengthBound r := by
  have hc : Fintype.card (Fin r × Fin r) ≤ 2^floorSize r := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact (floor_bounds r).2.1
  obtain ⟨q,hq⟩ := Scale.supply (floor_bounds r).1 hc
  exact ⟨_,_,_,construct hq hf⟩

end
end Frontier.Cuts
