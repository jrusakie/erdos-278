import Frontier.Abundant.Height

/-! A congruence of two counts at a sufficiently large private
factor is an equality. No primality or coprimality within a fraction. -/
namespace Frontier.Abundant
open Finset Orbit Anchor
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
variable {H : Finset I} {D : Finset ℕ} {M : ℕ}
theorem lift_ratio (hp : Private n A d) (a : I → ℕ) {x y : ℕ} (hx : x < d) (hy : y < d)
    (hc : Nat.Coprime q (plain (rest n d) A))
    (h₁ : numer n A d a x * denom n A d a y < q)
    (h₂ : numer n A d a y * denom n A d a x < q)
    (he : profile n A d a x ≡ profile n A d a y [MOD q]) :
    profile n A d a x = profile n A d a y := by
  let f := profile n A d a
  let p := plain (rest n d) A
  let m := numer n A d a
  let t := denom n A d a
  have hh (u v : ℕ) (hu : u < d) : f u * (t u * t v) = p * (m u * t v) := by
    rw [← Nat.mul_assoc,← Nat.mul_assoc,show f u * t u = p * m u from ratio hp a hu]
  have h₃ : f y * (t x * t y) = p * (m y * t x) := by
    rw [mul_comm (t x),hh y x hy]
  have hm : f x * (t x * t y) ≡ f y * (t x * t y) [MOD q] := he.mul_right _
  rw [hh x y hx,h₃] at hm
  have hr := Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one hm
  have hs : m x * t y = m y * t x := hr.eq_of_lt_of_lt h₁ h₂
  apply Nat.eq_of_mul_eq_mul_right (show 0 < t x * t y from
    Nat.mul_pos (denom_pos hp _ _) (denom_pos hp _ _))
  change f x * (t x * t y) = f y * (t x * t y)
  rw [hh x y hx,h₃,hs]

theorem read_word (hp : Private n s d) (h : Shape n s d D H) (ha : Full n (s \ H) d D a)
    {x y : ℕ} (hx : x < d) (hy : y < d)
    (he : profile n (s \ H) d a x = profile n (s \ H) d a y) : x = y := by
  have hw := (hear (short_private hp h ha) hx hy).mp he
  suffices hh : x ≡ y [MOD d] from hh.eq_of_lt_of_lt hx hy
  rw [product_lcm h]
  apply (agree_lcm (n := fun i : ↥D => i.val) (s := univ)).mp
  intro p _
  obtain ⟨i,hi,hi',he₁⟩ := ha.read p.property (h.base.1 _ p.property) x
  have ht := hw i hi
  unfold Anchor.low at hi'
  rw [hi'] at ht
  exact he₁.trans (ht.mp he₁).symm

end
end Frontier.Abundant
