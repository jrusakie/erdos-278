import Erdos278.Maximum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Sigma

/-!
# Congruences as cylinders on prime-power digits

We prove both directions of the digit correspondence and surjectivity
on one full period. Thus extracting a largest volume in the product gives
the largest number of covered residue classes with exactly the same period.
-/

noncomputable section
open scoped Classical
open Finset
namespace Erdos278

theorem mod_split (x m p : ℕ) :
    x % (m * p) = x % m + m * (x / m % p) := by
  have h := Nat.mod_add_div (x % (m * p)) m
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right m p), Nat.mod_mul_right_div_self] at h
  exact h.symm

theorem prime_digits_iff (x y p k : ℕ) :
    x ≡ y [MOD p ^ k] ↔ ∀ e < k, x / p ^ e % p = y / p ^ e % p := by
  constructor
  · intro h e he
    have h' : x % (p ^ e * p) = y % (p ^ e * p) := by
      rw [← pow_succ]
      exact h.of_dvd (pow_dvd_pow p he)
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y, h']
  · induction k with
    | zero => simp [Nat.ModEq, Nat.mod_one]
    | succ k ih =>
      intro h
      have hk : x % p ^ k = y % p ^ k :=
        ih (fun e he => h e (Nat.lt_succ_of_lt he))
      change x % p ^ (k + 1) = y % p ^ (k + 1)
      rw [pow_succ, mod_split, mod_split y, hk, h k (Nat.lt_succ_self _)]

theorem modEq_of_powers {n x y : ℕ}
    (h : ∀ p k : ℕ, Nat.Prime p → p ^ k ∣ n → x ≡ y [MOD p ^ k]) :
    x ≡ y [MOD n] := by
  rcases Nat.le_total x y with hxy | hyx
  · rw [Nat.modEq_iff_dvd' hxy, Nat.dvd_iff_prime_pow_dvd_dvd]
    exact fun p k hp hd => (Nat.modEq_iff_dvd' hxy).mp (h p k hp hd)
  · apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' hyx, Nat.dvd_iff_prime_pow_dvd_dvd]
    exact fun p k hp hd => (Nat.modEq_iff_dvd' hyx).mp (h p k hp hd).symm

/-- Position e starts at zero for the least significant digit. -/
abbrev Place (L : ℕ) := Σ p : L.primeFactors, Fin (L.factorization p.val)
abbrev Alphabet {L : ℕ} (j : Place L) := Fin j.fst.val
abbrev Digits (L : ℕ) := Word (Alphabet (L := L))

theorem base_prime {L : ℕ} (j : Place L) : j.fst.val.Prime :=
  Nat.prime_of_mem_primeFactors j.fst.property

instance alphabetNonempty {L : ℕ} (j : Place L) : Nonempty (Alphabet j) :=
  ⟨⟨0, (base_prime j).pos⟩⟩

def encode (L x : ℕ) : Digits L := fun j =>
  ⟨x / j.fst.val ^ j.snd.val % j.fst.val, Nat.mod_lt _ (base_prime j).pos⟩

def support (L n : ℕ) : Finset (Place L) :=
  univ.filter (fun j => j.snd.val < n.factorization j.fst.val)

@[simp] theorem mem_support {L n : ℕ} {j : Place L} :
    j ∈ support L n ↔ j.snd.val < n.factorization j.fst.val := by simp [support]

theorem modEq_iff_digits {L n : ℕ} (hL : L ≠ 0) (hn : n ∣ L) (x y : ℕ) :
    x ≡ y [MOD n] ↔ encode L x ∈ cylinder (support L n) (encode L y) := by
  have hn' := ne_zero_of_dvd_ne_zero hL hn
  constructor
  · intro h j hj
    have hd := ((base_prime j).pow_dvd_iff_le_factorization hn').mpr
      (le_refl (n.factorization j.fst.val))
    apply Fin.ext
    exact (prime_digits_iff _ _ _ _).mp (h.of_dvd hd) j.snd.val (mem_support.mp hj)
  · intro h
    apply modEq_of_powers
    intro p k hp hd
    rw [prime_digits_iff]
    intro e he
    have en := he.trans_le ((hp.pow_dvd_iff_le_factorization hn').mp hd)
    have eL := he.trans_le ((hp.pow_dvd_iff_le_factorization hL).mp (hd.trans hn))
    have hm : p ∈ L.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_of_factorization_pos (ne_of_gt ((Nat.zero_le e).trans_lt eL)), hL⟩
    let j : Place L := ⟨⟨p, hm⟩, ⟨e, eL⟩⟩
    exact congrArg Fin.val (h j (mem_support.mpr en))

theorem card_digits {L : ℕ} (hL : L ≠ 0) : Fintype.card (Digits L) = L := by
  unfold Digits Word
  rw [Fintype.card_pi, Fintype.prod_sigma]
  simp only [Alphabet, Fintype.card_fin, prod_const, card_univ]
  rw [prod_coe_sort L.primeFactors (fun p => p ^ L.factorization p)]
  exact (Nat.prod_primeFactors_pow_factorization hL).symm

def encodeEquiv {L : ℕ} (hL : L ≠ 0) : Fin L ≃ Digits L :=
  Equiv.ofBijective (fun x => encode L x.val) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by rw [Fintype.card_fin, card_digits hL]⟩
    intro x y he
    apply Fin.ext
    apply Nat.ModEq.eq_of_lt_of_lt _ x.isLt y.isLt
    rw [modEq_iff_digits hL (dvd_refl L)]
    exact fun j _ => congrFun he j)

end Erdos278
