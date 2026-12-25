import Frontier.Sieve.Primes

/-! No surviving edge can have a prime divisor larger than the
number of rows. Check a single step size for all large primes. -/
namespace Frontier.Sieve
open Finset Peel
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {n a b : I → ℕ} {G H : Edges I}
variable {i j u v : I} {d p k r s w h : ℕ} {x : I × ℕ}
variable {z : ℕ}

omit [Fintype I] in
theorem edge_pos (hn : ∀ i, 0 < n i) (i j : I) : 0 < edge n i j :=
  Nat.gcd_pos_of_pos_left _ (hn i)

theorem low (hn : ∀ i, 0 < n i) (hp : p.Prime) (i j : I) :
    (edge n i j).factorization p < height n := by
  by_contra ht
  have he := (hp.pow_dvd_iff_le_factorization (edge_pos hn i j).ne').mpr (le_of_not_gt ht)
  have hh : p^height n ≤ period n := Nat.le_of_dvd (span_pos hn _)
    (he.trans ((Nat.gcd_dvd_left _ _).trans (dvd_lcm (mem_univ i))))
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (period n)).not_ge
    ((Nat.pow_le_pow_left hp.two_le (height n)).trans hh)

theorem excess (hz : 0 < z) (hh : ∀ p : ℕ, p.Prime → z.factorization p ≤ h)
    (he : ¬ z ∣ alphabet r h) :
    r < z / z.gcd (alphabet r h) := by
  let D := alphabet r h
  have hn : z / z.gcd D ≠ 1 := by
    intro ht
    have hu := Nat.div_mul_cancel (Nat.gcd_dvd_left z D)
    rw [ht,one_mul] at hu
    exact he (hu ▸ Nat.gcd_dvd_right z D)
  obtain ⟨p,hp,hq⟩ := Nat.exists_prime_and_dvd hn
  have hg := hp.factorization_pos_of_dvd (residual_pos hz D).ne' hq
  rw [residual_val hz (pos r h)] at hg
  have hr : r < p := by
    by_contra ht
    have hd := (hp.pow_dvd_iff_le_factorization (pos r h).ne').mp
      (included hp (le_of_not_gt ht) h)
    have hm := hh p hp
    omega
  exact hr.trans_le (Nat.le_of_dvd (residual_pos hz D) hq)

theorem limited (hn : ∀ i, 0 < n i) (hr : Fintype.card I ≤ r)
    (hs : Stable n (moves I r (height n)) G) (he : (i,j) ∈ G) :
    edge n i j ∣ alphabet r (height n) := by
  by_contra ht
  let D := alphabet r (height n)
  have hv : (i,D) ∈ moves I r (height n) :=
    mem_product.mpr ⟨mem_univ _,mem_insert_self _ _⟩
  obtain ⟨u,hu,hc⟩ := blocked hs hv (mem_loose.mpr ⟨he,ht⟩)
  have hh := excess (edge_pos hn i u) (fun p hp => (low hn hp i u).le) (mem_loose.mp hu).2
  exact hh.not_ge (hc.trans ((card_le_univ _).trans hr))

end
end Frontier.Sieve
