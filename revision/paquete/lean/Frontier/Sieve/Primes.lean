import Frontier.Sieve.Exhaust

/-! Finite menu of steps, requiring only small prime arithmetic.
The same alphabet is used later with smaller parameters. -/
namespace Frontier.Sieve
open Finset Peel
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {n a b : I → ℕ} {G H : Edges I}
variable {i j u v : I} {d p k r s w h : ℕ} {x : I × ℕ}
variable {z q : ℕ}

def alphabet (r h : ℕ) := ∏ p ∈ r.primesLE, p^h

def stride (z p t : ℕ) := p^t * (ordCompl[p] z)

def moves (I : Type*) [Fintype I] (r h : ℕ) :=
  (univ : Finset I) ×ˢ insert (alphabet r h)
    ((r.primesLE ×ˢ range h).image fun t => stride (alphabet r h) t.1 t.2)

theorem pos (r h : ℕ) : 0 < alphabet r h :=
  prod_pos fun _ hp => Nat.pow_pos (Nat.mem_primesLE.mp hp).2.pos

theorem included (hp : p.Prime) (hr : p ≤ r) (h : ℕ) :
    p^h ∣ alphabet r h :=
  dvd_prod_of_mem (fun t => t^h) (Nat.mem_primesLE.mpr ⟨hr,hp⟩)

theorem small (hp : p.Prime) (he : p ∣ alphabet r h) : p ≤ r := by
  by_contra ht
  apply (hp.coprime_iff_not_dvd.mp _ he)
  refine Nat.coprime_prod_right_iff.mpr fun t hm =>
    ((Nat.coprime_primes hp (Nat.mem_primesLE.mp hm).2).mpr ?_).pow_right _
  rintro rfl
  exact ht (Nat.mem_primesLE.mp hm).1

theorem fits (hz : 0 < z)
    (ht : ∀ p : ℕ, p.Prime → p ∣ z → p ≤ r ∧ z.factorization p ≤ h) :
    z ∣ alphabet r h := by
  refine (Nat.factorization_le_iff_dvd hz.ne' (pos r h).ne').mp ?_
  intro p
  by_cases hp : p.Prime
  · by_cases he : p ∣ z
    · obtain ⟨hr,hh⟩ := ht p hp he
      exact hh.trans ((hp.pow_dvd_iff_le_factorization (pos r h).ne').mp (included hp hr h))
    rw [Nat.factorization_eq_zero_of_not_dvd he]
    exact Nat.zero_le _
  rw [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact Nat.zero_le _

theorem level (hp : p.Prime) (hz : 0 < z) (t : ℕ) : (stride z p t).factorization p = t := by
  rw [stride,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (Nat.ordCompl_pos p hz.ne').ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_ordCompl hp hz.ne'),
    hp.factorization_pow,Finsupp.single_eq_same,Nat.add_zero]

theorem divides_stride (hp : p.Prime) (hz : 0 < z) (hq : 0 < q) (he : q ∣ z) (t : ℕ) :
    q ∣ stride z p t ↔ q.factorization p ≤ t := by
  constructor
  · intro hm
    have hu : 0 < stride z p t := Nat.mul_pos (Nat.pow_pos hp.pos) (Nat.ordCompl_pos p hz.ne')
    exact ((Nat.factorization_le_iff_dvd hq.ne' hu.ne').mpr hm p).trans_eq (level hp hz t)
  intro hl
  have hh := Nat.mul_dvd_mul (pow_dvd_pow p hl) (Nat.ordCompl_dvd_ordCompl_of_dvd he p)
  rwa [Nat.ordProj_mul_ordCompl_eq_self] at hh

theorem exists_move (i : I) (hp : p.Prime) (hr : p ≤ r) (hk : k < h) :
    (i,stride (alphabet r h) p k) ∈ moves I r h := by
  refine mem_product.mpr ⟨mem_univ _,mem_insert_of_mem ?_⟩
  exact mem_image.mpr ⟨(p,k),mem_product.mpr
    ⟨Nat.mem_primesLE.mpr ⟨hr,hp⟩,mem_range.mpr hk⟩,rfl⟩

end
end Frontier.Sieve
