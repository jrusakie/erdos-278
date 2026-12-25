import Frontier.Reserve.Pair

/-! Scale by a large prime. Replace copies of a smaller factor one
at a time until the desired interval is reached. -/
namespace Frontier.Reserve
open Finset Real
open scoped Classical
noncomputable section
open Forcing
variable {R : ℕ → Prop} {N p q z : ℕ} {η : ℝ}

def Clean (R : ℕ → Prop) (N t : ℕ) :=
  t.Coprime N ∧ ∀ p : ℕ, p.Prime → R p → t.Coprime p

theorem Fresh.clean (hp : Fresh R N p) : Clean R N p := by
  refine ⟨hp.2.2,?_⟩
  intro q hq hr
  exact (Nat.coprime_primes hp.1 hq).mpr (by rintro rfl; exact hp.2.1 hr)

theorem Clean.mul (hp : Clean R N p) (hq : Clean R N q) : Clean R N (p*q) :=
  ⟨hp.1.mul_left hq.1,fun i hi hr => (hp.2 i hi hr).mul_left (hq.2 i hi hr)⟩

theorem Clean.pow (hp : Clean R N p) (m : ℕ) : Clean R N (p^m) :=
  ⟨hp.1.pow_left m,fun i hi hr => (hp.2 i hi hr).pow_left m⟩

theorem tune (hp : Clean R N p) (hq : Clean R N q) (he : 0 < η) (hb : (q:ℝ) ≤ (1+η)*p)
    (x : ℝ) (m : ℕ) (hz : Clean R N z) (hl : (z:ℝ)*p^m ≤ x) (hu : x < (z:ℝ)*q^m) :
    ∃ t : ℕ, Clean R N t ∧ x < t ∧ (t:ℝ) ≤ (1+η)*x := by
  induction m generalizing z with
  | zero => simp only [pow_zero,mul_one] at hl hu; linarith
  | succ m ih =>
    rw [pow_succ'] at hl hu
    by_cases h : x < (z:ℝ)*q*p^m
    · refine ⟨z*q*p^m,(hz.mul hq).mul (hp.pow _),by push_cast; exact h,?_⟩
      push_cast
      apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 1+η))
      linarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (z:ℝ)*p^m)]
    apply ih (hz.mul hq)
    · push_cast
      exact not_lt.mp h
    · push_cast
      rwa [mul_assoc]

theorem multiplier (hr : Bands R) (he : 0 < η) :
    ∃ (m : ℕ) (X : ℝ), 1 ≤ X ∧ ∀ x ≥ X, ∀ N : ℕ, 0 < N → log N ≤ slope*x →
      ∀ y : ℝ, x*(512*x)^m ≤ y →
      ∃ t : ℕ, Clean R N t ∧ y < t ∧ (t:ℝ) ≤ (1+η)*y := by
  obtain ⟨b,A,hb,hA,hp⟩ := pairs hr he
  obtain ⟨D,hD,hh⟩ := single hr
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt 512 (show 1 < 1+b by linarith)
  refine ⟨m,max A D,hA.trans (le_max_left _ _),?_⟩
  intro x hx N hn hN y hy
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hx
  obtain ⟨p,q,hp',hq,hu,hl,he'⟩ := hp x h₁ N hn hN
  have hx' : 0 < x := by linarith
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr hq.1.pos
  have heq : x ≤ y/(q:ℝ)^m := by
    rw [le_div_iff₀ (by positivity : 0 < (q:ℝ)^m)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq'.le hu m) hx'.le).trans hy
  obtain ⟨z,hz,hz',hz''⟩ := hh _ (h₂.trans heq) N hn
    (hN.trans (mul_le_mul_of_nonneg_left heq slope_pos.le))
  refine tune hp'.clean hq.clean he he' y m hz.clean ?_ ((div_lt_iff₀ (by positivity)).mp hz')
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (q:ℝ)^m)] at hz''
  have ha : 512*(p:ℝ)^m ≤ q^m := by
    have hh := pow_le_pow_left₀ (by positivity) hl m
    rw [mul_pow] at hh
    exact (mul_le_mul_of_nonneg_right hm.le (by positivity)).trans hh
  have hq'' := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) z)
  linarith

end
end Frontier.Reserve
