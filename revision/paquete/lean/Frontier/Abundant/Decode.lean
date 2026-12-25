import Frontier.Abundant.Lift
import Frontier.Abundant.Residue

/-! Any one residue of the hole count recovers the corresponding
word of an injection. -/
namespace Frontier.Abundant
open Finset Orbit Anchor
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
variable {H : Finset I} {D : Finset ℕ} {M : ℕ}
structure Large (n : I → ℕ) (s H : Finset I) (d : ℕ) (D : Finset ℕ) (M : ℕ) : Prop where
  pos : 0 < M
  short : ∀ i ∈ s \ H, rest n d i ≤ M
  long : ∀ i ∈ H, (M^D.card)^2 < rest n d i

theorem decode (hp : Private n s d) (h : Shape n s d D H) (ha : Full n (s \ H) d D a)
    (hu : Large n s H d D M) (hi : i ∈ H)
    (hx : Injection s H d a x) (hy : Injection s H d a y)
    (he : (clear n s x).card ≡ (clear n s y).card [MOD rest n d i]) :
    x i = y i := by
  have ht := h.subset hi
  have hc : Nat.Coprime (rest n d i) (factor (rest n d) H i) := by
    refine Nat.Coprime.mul_right ((Nat.coprime_self_sub_right (hp.large i ht).le).mpr
      (Nat.coprime_one_right _)) (Nat.Coprime.prod_right fun j hj => ?_)
    exact hp.sep i ht j (h.subset (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm
  have he' := (isolate hp h ha hx hi).symm.trans (he.trans (isolate hp h ha hy hi))
  have hm := Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one he'
  have hc' : Nat.Coprime (rest n d i) (plain (rest n d) (s \ H)) := by
    apply Nat.Coprime.prod_right
    intro j hj
    exact hp.sep _ ht _ (mem_sdiff.mp hj).1 (fun hk => (mem_sdiff.mp hj).2 (hk ▸ hi))
  have ht' (u v : ℕ) : numer n (s \ H) d a u * denom n (s \ H) d a v < rest n d i := by
    have hu' := height h ha hu.pos hu.short u
    have hv' := height h ha hu.pos hu.short v
    exact (Nat.mul_le_mul (hu'.1.trans hu'.2) hv'.2).trans_lt
      (by rw [← sq]; exact hu.long _ hi)
  have hl := hx.small _ hi
  have hr := hy.small _ hi
  exact read_word hp h ha hl hr
    (lift_ratio (short_private hp h ha) _ hl hr hc' (ht' _ _) (ht' _ _) hm)

end
end Frontier.Abundant
