import Frontier.Six.Quantifiers
import Frontier.Six.Common
import Frontier.Scale.Interval

/-! Distinct inputs with both behaviour under prefix replacement
and a closed formula for the ordinary maximum. -/
namespace Frontier.Six
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {m : ℕ} {n a b x y : I → ℕ}
variable {S T U V : Finset I} {i j u v : I} {B : Finset (Finset I)} {C : List (I → ℕ)}
open Filter CongruenceCovering

theorem distinct (g : ℕ) (hg : 0 < g) :
    ∃ n : Fin (g+1) → ℕ, (∀ u, 0 < n u) ∧ Function.Injective n ∧
      ∀ u v, u ≠ v → (n u).gcd (n v) = g := by
  have hc : Fintype.card (Fin (g+1)) ≤ 2^(g+8) := by
    rw [Fintype.card_fin]
    have := Nat.lt_two_pow_self (n:=g+8)
    omega
  obtain ⟨p,hp⟩ := Scale.supply (by omega) hc
  refine ⟨fun i => g*p i,fun i => Nat.mul_pos hg (hp.prime i).pos,
    fun _ _ he => hp.unique (Nat.eq_of_mul_eq_mul_left hg he),?_⟩
  intro u v he
  have hh := (Nat.coprime_primes (hp.prime u) (hp.prime v)).mpr (hp.unique.ne he)
  rw [Nat.gcd_mul_left,hh.gcd_eq_one,mul_one]

theorem family (m : ℕ) (hm : 7 ≤ m) :
    ∃ n : Fin (2*m+1) → ℕ, Function.Injective n ∧ Shape m n ∧
      (∃ i j, peak n i j ∧
        IsGreatest {δ : ℝ | ∃ b, HasNatDensity {x : ℕ | Covered n b x} δ} (cap n (pair n i j)) ∧
        (∀ u, place univ i j u < n u) ∧
        HasNatDensity {x : ℕ | Covered n (fun u => (place univ i j u : ℤ)) x} (cap n (pair n i j))) ∧
      (∃ C, Fixed n C ∧ C.length = (2*m+1).choose (m+1)) ∧
      (∀ C, Fixed n C → (2*m+1).choose (m+1) ≤ C.length) ∧
      2^m ≤ (2*m+1).choose (m+1) ∧
      (∃ C, Adaptive n C ∧ C.length = 6) ∧ (∀ C, Pairs n C → 6 ≤ C.length) := by
  have hg : 0 < 2*m := by omega
  obtain ⟨n,hn,hi,hc⟩ := distinct _ hg
  have hs : Shape m n := ⟨by omega,Fintype.card_fin _,hn,hc⟩
  obtain ⟨i,j,hp⟩ := peak_exists hg hs.size n
  obtain ⟨hk,hl,hf,_⟩ := common_price hg hs.size hn hc hp
  exact ⟨n,hi,hs,⟨i,j,hp,hk,hl,hf⟩,quantifiers hs hm⟩

end
end Frontier.Six
