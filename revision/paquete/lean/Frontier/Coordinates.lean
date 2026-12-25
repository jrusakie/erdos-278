import Frontier.Arithmetic
import Mathlib.Data.Nat.ChineseRemainder

/-! Simultaneous coordinates for all divisors of a period. A low digit
can be changed without disturbing any higher digits. In general using
the least representative modulo d in place of low does *not* work. -/

namespace Frontier
open Finset
noncomputable section

/-- Lift the low digits by zero extension separately at each prime. -/
def lowWitness (q d x : ℕ) : { k // ∀ p ∈ q.primeFactors,
    k ≡ x % (p ^ d.factorization p) [MOD p ^ q.factorization p] } :=
  (Nat.chineseRemainderOfFinset
    (fun p : ℕ => x % (p ^ d.factorization p))
    (fun p : ℕ => p ^ q.factorization p) q.primeFactors
    (fun _ hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (fun _ ha _ hb hab => Nat.Coprime.pow _ _
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
        (Nat.prime_of_mem_primeFactors hb)).mpr hab)))

def low (q d x : ℕ) := (lowWitness q d x).val

theorem low_spec {q p : ℕ} (d x : ℕ) (hp : p ∈ q.primeFactors) :
    low q d x ≡ x % (p ^ d.factorization p) [MOD p ^ q.factorization p] := by
  exact (lowWitness q d x).property p hp

theorem check_prime_power {a b n : ℕ}
    (h : ∀ p k : ℕ, Nat.Prime p → p ^ k ∣ n → a ≡ b [MOD p ^ k]) :
    a ≡ b [MOD n] := by
  rcases Nat.le_total a b with hab | hba
  · rw [Nat.modEq_iff_dvd' hab]
    exact (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
      (fun p k hp hd => (Nat.modEq_iff_dvd' hab).mp (h p k hp hd))
  · apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' hba]
    exact (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
      (fun p k hp hd => (Nat.modEq_iff_dvd' hba).mp (h p k hp hd).symm)

variable {q d n : ℕ}

theorem low_left (hq : 0 < q) (hd : d ∣ q) (x : ℕ) : low q d x ≡ x [MOD d] := by
  have hd0 := Nat.pos_of_dvd_of_pos hd hq
  apply check_prime_power
  intro p k hp hk
  by_cases hk' : k = 0
  · rw [hk', pow_zero]; exact Nat.modEq_one
  have hi := Nat.mem_primeFactors.mpr
    ⟨hp, (dvd_pow_self p hk').trans (hk.trans hd), hq.ne'⟩
  have h₁ := (hp.pow_dvd_iff_le_factorization hq.ne').mp (hk.trans hd)
  have h₂ := (hp.pow_dvd_iff_le_factorization hd0.ne').mp hk
  exact ((low_spec d x hi).of_dvd (pow_dvd_pow _ h₁)).trans
    ((Nat.mod_modEq _ _).of_dvd (pow_dvd_pow _ h₂))

theorem low_right (hq : 0 < q) (hd : 0 < d) (hn : n ∣ q)
    {x y : ℕ} (h : x ≡ y [MOD n.gcd d]) : low q d x ≡ low q d y [MOD n] := by
  apply check_prime_power
  intro p k hp hk
  by_cases hk' : k = 0
  · rw [hk', pow_zero]; exact Nat.modEq_one
  have hi := Nat.mem_primeFactors.mpr
    ⟨hp, (dvd_pow_self p hk').trans (hk.trans hn), hq.ne'⟩
  have h₁ := (hp.pow_dvd_iff_le_factorization hq.ne').mp (hk.trans hn)
  refine ((low_spec d x hi).of_dvd (pow_dvd_pow _ h₁)).trans
    (Nat.ModEq.trans ?_ ((low_spec d y hi).of_dvd (pow_dvd_pow _ h₁)).symm)
  rcases Nat.le_total k (d.factorization p) with hl | hr
  · have hm := h.of_dvd (Nat.dvd_gcd hk ((hp.pow_dvd_iff_le_factorization hd.ne').mpr hl))
    exact ((Nat.mod_modEq _ _).of_dvd (pow_dvd_pow _ hl)).trans
      (hm.trans ((Nat.mod_modEq _ _).of_dvd (pow_dvd_pow _ hl)).symm)
  · have hm : x % (p ^ d.factorization p) = y % (p ^ d.factorization p) :=
      h.of_dvd (Nat.dvd_gcd ((pow_dvd_pow _ hr).trans hk)
        ((hp.pow_dvd_iff_le_factorization hd.ne').mpr le_rfl))
    rw [hm]

def pack (q d y z : ℕ) := (low q d y + d * z) % q

theorem pack_left (hq : 0 < q) (hd : d ∣ q) (y z : ℕ) : pack q d y z ≡ y [MOD d] := by
  unfold pack Nat.ModEq
  rw [Nat.mod_mod_of_dvd _ hd, Nat.add_mul_mod_self_left]
  exact low_left hq hd _

theorem scale_mod {s t : ℕ} (h : s ≡ t [MOD n / n.gcd d]) :
    d * s ≡ d * t [MOD n] := by
  have he : n ∣ d * (n / n.gcd d) := by
    conv_lhs => rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left n d)]
    exact mul_dvd_mul_right (Nat.gcd_dvd_right n d) _
  exact (h.mul_left' _).of_dvd he

theorem pack_iff (hq : 0 < q) (hd : d ∣ q) (hn : n ∣ q) (x y s t : ℕ) :
    pack q d x s ≡ pack q d y t [MOD n] ↔
      x ≡ y [MOD n.gcd d] ∧ s ≡ t [MOD n / n.gcd d] := by
  constructor
  · intro h
    have hg : x ≡ y [MOD n.gcd d] :=
      ((pack_left hq hd _ s).symm.of_dvd (Nat.gcd_dvd_right n d)).trans
        ((h.of_dvd (Nat.gcd_dvd_left n d)).trans
          ((pack_left hq hd _ t).of_dvd (Nat.gcd_dvd_right _ _)))
    have hh := low_right hq (Nat.pos_of_dvd_of_pos hd hq) hn hg
    unfold pack Nat.ModEq at h
    rw [Nat.mod_mod_of_dvd _ hn, Nat.mod_mod_of_dvd _ hn] at h
    exact ⟨hg, (hh.add_left_cancel h).cancel_left_div_gcd (Nat.pos_of_dvd_of_pos hn hq)⟩
  · rintro ⟨hx,hs⟩
    unfold pack Nat.ModEq
    rw [Nat.mod_mod_of_dvd _ hn, Nat.mod_mod_of_dvd _ hn]
    exact (low_right hq (Nat.pos_of_dvd_of_pos hd hq) hn hx).add (scale_mod hs)

def packPair (q d : ℕ) (a : ℕ × ℕ) := pack q d a.1 a.2

theorem pack_bij (hq : 0 < q) (hd : d ∣ q) :
    Set.BijOn (packPair q d) (↑(range d ×ˢ range (q/d))) (↑(range q)) := by
  have hto : Set.MapsTo (packPair q d) (↑(range d ×ˢ range (q/d))) (↑(range q)) :=
    fun a _ => mem_range.mpr (Nat.mod_lt _ hq)
  have hi : Set.InjOn (packPair q d) (↑(range d ×ˢ range (q/d))) := by
    rintro ⟨x,s⟩ hx ⟨y,t⟩ hy he
    have hh := (pack_iff hq hd (dvd_refl q) x y s t).mp (congrArg (· % q) he)
    rw [Nat.gcd_eq_right hd] at hh
    simp only [mem_coe, mem_product, mem_range] at hx hy
    exact Prod.ext (hh.1.eq_of_lt_of_lt hx.1 hy.1) (hh.2.eq_of_lt_of_lt hx.2 hy.2)
  exact ⟨hto, hi, surjOn_of_injOn_of_card_le _ hto hi (by simp [Nat.mul_div_cancel' hd])⟩

theorem pack_repr (hq : 0 < q) (hd : d ∣ q) (x : ℕ) :
    ∃ z, z < q / d ∧ pack q d (x % d) z = x % q := by
  obtain ⟨⟨y,z⟩, hy, hx⟩ := (pack_bij hq hd).2.2 (mem_range.mpr (Nat.mod_lt x hq))
  simp only [mem_coe, mem_product, mem_range] at hy
  change pack q d y z = x % q at hx
  have he := pack_left hq hd y z
  unfold Nat.ModEq at he
  rw [hx, Nat.mod_mod_of_dvd _ hd, Nat.mod_eq_of_lt hy.1] at he
  exact ⟨z,hy.2,by rw [he, hx]⟩

theorem pack_sum (hq : 0 < q) (hd : d ∣ q) (F : ℕ → ℕ) :
    ∑ x ∈ range q, F x =
      ∑ z ∈ range (q / d), ∑ y ∈ range d, F (pack q d y z) := by
  rw [sum_comm (s := range (q / d)), ← sum_product']
  have he := pack_bij hq hd
  exact (sum_nbij _ (fun a ha => he.1 ha) he.2.1 he.2.2 (fun _ _ => rfl)).symm

end
end Frontier
