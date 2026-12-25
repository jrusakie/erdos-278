import Frontier.Align
import Mathlib.Data.ZMod.Basic

/-! A direct modular implementation of the two-specialization argument
in jrusakie/erdos-278, cb4b2f8. Peel off one shared prime using pack.
No list of the prime-power digits of a modulus is required. -/
namespace Frontier.Compact
open Finset
open scoped Classical
noncomputable section

abbrev Array3 := ℕ → ℕ → ℕ → ℤ

/-- All columns for one pair of classes are proportional to at most
q/n columns. For the upper bound we only need a factorization. -/
def Factors (q n : ℕ) (R : Array3) (a b : ℕ) :=
  ∃ (f : ℕ → ℕ) (B : ℕ → ℤ), (∀ j, f j < q/n) ∧
  ∀ x y, x ≡ a [MOD n] → y ≡ b [MOD n] →
    ∃ C : ℕ → ℤ, ∀ j, R x y j = B j * C (f j)

structure Code (q : ℕ) (R : Array3) : Prop where
  fst : ∀ x y j, (R x y j : ZMod 2) = if x ≡ j [MOD q] then 1 else 0
  snd : ∀ x y j, (R x y j : ZMod 3) = if y ≡ j [MOD q] then 1 else 0
  span : ∀ n, n ∣ q → ∀ a b, Factors q n R a b

def link (x y j : ℕ) : ℤ :=
  (if x=j then 3 else 0) - (if y=j then 2 else 0)

def enlarge (p : ℕ) (z : ℕ → ℕ) (R : Array3) : Array3 :=
  fun x y j => link (x%p) (y%p) (j%p) * R (z x) (z y) (z j)

variable {q p n : ℕ} {R : Array3} {z : ℕ → ℕ}

theorem split (hq : 0 < q) (hd : p ∣ q) (hn : n ∣ q)
    (hz : ∀ x, pack q p (x%p) (z x) = x%q) (x y : ℕ) :
    x ≡ y [MOD n] ↔ x%p ≡ y%p [MOD n.gcd p] ∧ z x ≡ z y [MOD n / n.gcd p] := by
  rw [← pack_iff hq hd hn,hz,hz]
  unfold Nat.ModEq
  rw [Nat.mod_mod_of_dvd _ hn,Nat.mod_mod_of_dvd _ hn]

theorem low_spec (hq : 0 < q) (hp : p.Prime) (hd : p ∣ q)
    (hz : ∀ x, pack q p (x%p) (z x) = x%q) (x y : ℕ) :
    x ≡ y [MOD q] ↔ x%p = y%p ∧ z x ≡ z y [MOD q/p] := by
  rw [split hq hd (dvd_refl q) hz,Nat.gcd_eq_right hd]
  exact and_congr_left fun _ =>
    ⟨fun h => h.eq_of_lt_of_lt (Nat.mod_lt _ hp.pos) (Nat.mod_lt _ hp.pos),fun h => h ▸ Nat.ModEq.refl _⟩

theorem mul_code (hp : 0 < p) (x y : ℕ) :
    x%p + p*y < p*(y+1) := by
  rw [Nat.mul_add,Nat.mul_one]
  have := Nat.mod_lt x hp
  omega

theorem enlarge_factors (hq : 0 < q) (hp : p.Prime) (hd : p ∣ q) (hn : n ∣ q)
    (hz : ∀ x, pack q p (x%p) (z x) = x%q) (hr : Code (q/p) R) (a b : ℕ) :
    Factors q n (enlarge p z R) a b := by
  obtain ⟨f,B,hf,hR⟩ := hr.span _ (rest_dvd hd hn) (z a) (z b)
  rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right n p) with he|he
  · rw [he,Nat.div_one] at hf hR
    have hm : n ∣ q / p := by simpa only [he,Nat.div_one] using rest_dvd hd hn
    have hl : q/n = p*(q/p/n) := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_dvd_of_pos hn hq)
      rw [Nat.div_mul_cancel hn,Nat.mul_assoc,Nat.div_mul_cancel hm,Nat.mul_div_cancel' hd]
    refine ⟨fun j => j%p + p * f (z j),fun j => B (z j),fun j => ?_,?_⟩
    · rw [hl]
      exact (mul_code hp.pos j _).trans_le (Nat.mul_le_mul_left p (hf _))
    intro x y hx hy
    have hx' := ((split hq hd hn hz x a).mp hx).2
    have hy' := ((split hq hd hn hz y b).mp hy).2
    rw [he,Nat.div_one] at hx' hy'
    obtain ⟨C,hC⟩ := hR _ _ hx' hy'
    refine ⟨fun j => link (x%p) (y%p) (j%p) * C (j/p),fun j => ?_⟩
    dsimp only
    rw [enlarge,hC,Nat.add_mul_mod_self_left,Nat.mod_mod,
      Nat.add_mul_div_left _ _ hp.pos,Nat.div_eq_of_lt (Nat.mod_lt _ hp.pos),Nat.zero_add]
    ring
  · rw [he] at hf hR
    have hm : p ∣ n := he ▸ Nat.gcd_dvd_left n p
    have hl : q/p/(n/p) = q/n := by rw [Nat.div_div_eq_div_mul,Nat.mul_div_cancel' hm]
    refine ⟨fun j => f (z j),fun j => link (a%p) (b%p) (j%p)*B (z j),
      fun j => (hf _).trans_eq hl,?_⟩
    intro x y hx hy
    have hx' := ((split hq hd hn hz x a).mp hx).2
    have hy' := ((split hq hd hn hz y b).mp hy).2
    rw [he] at hx' hy'
    obtain ⟨C,hC⟩ := hR _ _ hx' hy'
    have h₁ : x%p = a%p := hx.of_dvd hm
    have h₂ : y%p = b%p := hy.of_dvd hm
    refine ⟨C,fun j => ?_⟩
    rw [enlarge,h₁,h₂,hC,mul_assoc]

theorem link_two (x y j : ℕ) :
    (link x y j : ZMod 2) = if x=j then 1 else 0 := by
  by_cases hx : x=j <;> by_cases hy : y=j <;> simp [link,hx,hy] <;> decide

theorem link_three (x y j : ℕ) :
    (link x y j : ZMod 3) = if y=j then 1 else 0 := by
  by_cases hx : x=j <;> by_cases hy : y=j <;> simp [link,hx,hy] <;> decide

theorem code (q : ℕ) (hq : 0 < q) : ∃ R, Code q R := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases h : q = 1
    · subst q
      refine ⟨fun _ _ _ => 1,⟨by simp [Nat.modEq_one],by simp [Nat.modEq_one],?_⟩⟩
      intro n hn a b
      rw [Nat.dvd_one.mp hn]
      exact ⟨fun _ => 0,fun _ => 1,fun _ => by norm_num,fun _ _ _ _ => ⟨fun _ => 1,by simp⟩⟩
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨R,hr⟩ := ih (q/p) (Nat.div_lt_self hq hp.one_lt)
      (Nat.div_pos (Nat.le_of_dvd hq hd) hp.pos)
    choose z _ hz using fun x => pack_repr hq hd x
    refine ⟨enlarge p z R,⟨?_,?_,fun _ hn => enlarge_factors hq hp hd hn hz hr⟩⟩
    · intro x y j
      rw [enlarge,Int.cast_mul,link_two,hr.fst]
      by_cases he : x%p = j%p <;> simp [low_spec hq hp hd hz,he]
    · intro x y j
      rw [enlarge,Int.cast_mul,link_three,hr.snd]
      by_cases he : y%p = j%p <;> simp [low_spec hq hp hd hz,he]

end
end Frontier.Compact
