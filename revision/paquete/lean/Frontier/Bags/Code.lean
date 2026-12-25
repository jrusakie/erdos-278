import Frontier.Bags.Notes

/-! CRT across the small primes. All tests are on the same bag.
No word of length Q is generated. -/
namespace Frontier.Bags
open Finset Sieve
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c : I → ℕ} {S A B U V : Finset I}
variable {F K : Finset (Finset I)} {i j : I} {d r p q t h w : ℕ}

def Equal (d : ℕ) (S : Finset I) (a b : I → ℕ) := Orbit.Same (fun _ => d) S a b

theorem Equal.refl (d : ℕ) (S : Finset I) (a : I → ℕ) : Equal d S a a :=
  fun _ _ _ _ _ _ _ => Iff.rfl

theorem Equal.symm (ha : Equal d S a b) : Equal d S b a :=
  fun _ hi _ hj e he hf => (ha _ hi _ hj e he hf).symm

theorem Equal.trans (ha : Equal d S a b) (hb : Equal d S b c) : Equal d S a c :=
  fun _ hi _ hj e he hf => (ha _ hi _ hj e he hf).trans (hb _ hi _ hj e he hf)

theorem Equal.restrict (ha : Equal d S a b) (hu : U ⊆ S) : Equal d U a b :=
  fun _ hi _ hj => ha _ (hu hi) _ (hu hj)

theorem Equal.of_eq (he : ∀ i ∈ S, a i = b i) (d : ℕ) : Equal d S a b := by
  intro i hi j hj e _ _
  rw [he i hi,he j hj]

theorem proj (hp : p.Prime) (hr : p ≤ r) (h : ℕ) : (Sieve.alphabet r h).factorization p = h := by
  let V := r.primesLE.erase p
  let z := ∏ t ∈ V, t^h
  have hc : Nat.Coprime p z := by
    refine Nat.coprime_prod_right_iff.mpr fun t ht =>
      ((Nat.coprime_primes hp (Nat.mem_primesLE.mp (mem_erase.mp ht).2).2).mpr
        (mem_erase.mp ht).1.symm).pow_right _
  have hz : 0 < z := prod_pos fun _ ht => Nat.pow_pos
    (Nat.mem_primesLE.mp (mem_erase.mp ht).2).2.pos
  have he : Sieve.alphabet r h = p^h*z :=
    (mul_prod_erase _ (fun t => t^h) (Nat.mem_primesLE.mpr ⟨hr,hp⟩)).symm
  rw [he,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hz.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hc),
    hp.factorization_pow,Finsupp.single_eq_same,Nat.add_zero]

theorem all_powers (hp : ∀ p ∈ r.primesLE, ∀ t ≤ h,
    a i ≡ a j [MOD p^t] ↔ b i ≡ b j [MOD p^t])
    (hd : d ∣ Sieve.alphabet r h) : a i ≡ a j [MOD d] ↔ b i ≡ b j [MOD d] := by
  have hh (p t : ℕ) (hc : p.Prime) (ht : p^t ∣ d) :
      a i ≡ a j [MOD p^t] ↔ b i ≡ b j [MOD p^t] := by
    by_cases hz : t=0
    · simp [hz,Nat.ModEq,Nat.mod_one]
    have hl := ht.trans hd
    have hr := small hc ((dvd_pow_self _ hz).trans hl)
    have hu := (hc.pow_dvd_iff_le_factorization (Sieve.pos r h).ne').mp hl
    rw [proj hc hr h] at hu
    exact hp p (Nat.mem_primesLE.mpr ⟨hr,hc⟩) t hu
  exact ⟨fun hx => check_prime_power fun p k hq hk => (hh p k hq hk).mp (hx.of_dvd hk),
    fun hx => check_prime_power fun p k hq hk => (hh p k hq hk).mpr (hx.of_dvd hk)⟩

end
end Frontier.Bags
