import Frontier.Hybrid.Part
import Frontier.Coordinates

/-! Reproduce pack exactly using the factorization of d only. -/
namespace Frontier.Hybrid
open Finset Difference
variable {q d p x : ℕ}

theorem outside_zero (hq : 0 < q) (d x : ℕ) : low q d x ≡ 0 [MOD outside q d] := by
  apply check_prime_power
  intro p k hp hk
  by_cases he : k = 0
  · rw [he,pow_zero]
    exact Nat.modEq_one
  have hm := (dvd_pow_self p he).trans hk
  have hh : ¬p ∣ d := fun hv => within hq hp hv hm
  have hf : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp,hm.trans (outside_dvd _ _),hq.ne'⟩
  have hz := low_spec d x hf
  rw [Nat.factorization_eq_zero_of_not_dvd hh,pow_zero,Nat.mod_one] at hz
  exact hz.of_dvd (pow_dvd_pow _ ((hp.pow_dvd_iff_le_factorization hq.ne').mp
    (hk.trans (outside_dvd _ _))))

def factors (d : ℕ) := 0 :: d.primeFactors.sort (· ≤ ·)

def residue (m v : ℕ) : Rule := if h : 0 < m then some ⟨m,v,h⟩ else none

def conditions (q d x p : ℕ) : Rule :=
  if p = 0 then residue (outside q d) 0
  else residue (part q p) (x % (p ^ d.factorization p))

theorem rule (m v z : ℕ) (hm : 0 < m) : Allows (residue m v) 0 z ↔ z ≡ v [MOD m] := by
  rw [residue,dite_eq_left hm,Allows,zero_add]
  exact ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩

theorem at_zero (hq : 0 < q) (d x z : ℕ) :
    Allows (conditions q d x 0) 0 z ↔ z ≡ 0 [MOD outside q d] := by
  rw [conditions,ite_eq_left rfl]
  exact rule _ _ _ (Nat.div_pos (Nat.le_of_dvd hq (part_dvd q d)) (part_pos hq d))

theorem at_prime (hq : 0 < q) (hp : p.Prime) (d x z : ℕ) :
    Allows (conditions q d x p) 0 z ↔ z ≡ x % (p ^ d.factorization p) [MOD p ^ q.factorization p] := by
  rw [conditions,ite_eq_right hp.ne_zero,rule _ _ _ (part_pos hq p),prime_part hq hp]

theorem consistent (hq : 0 < q) (hd : d ∣ q) (x : ℕ) :
    Allows (merge (factors d) (conditions q d x)) 0 (low q d x) := by
  rw [merged]
  intro p hp
  rcases List.mem_cons.mp hp with he|hp
  · subst p
    exact (at_zero hq _ _ _).mpr (outside_zero hq _ _)
  · have hh : p ∈ d.primeFactors := by simpa using hp
    obtain ⟨hp,hp',_⟩ := Nat.mem_primeFactors.mp hh
    exact (at_prime hq hp _ _ _).mpr
      (low_spec d x (Nat.mem_primeFactors.mpr ⟨hp,hp'.trans hd,hq.ne'⟩))

def liftLow (q d x : ℕ) := (data (merge (factors d) (conditions q d x))).offset

theorem agrees (hq : 0 < q) (hd : d ∣ q) (x : ℕ) :
    liftLow q d x ≡ low q d x [MOD q] := by
  have hh := consistent hq hd x
  cases he : merge (factors d) (conditions q d x) with
  | none => rw [he] at hh; exact hh.elim
  | some v =>
    have hv (p) (hp : p ∈ factors d) := some_value he p hp
    rw [liftLow,he]
    change v.offset ≡ _ [MOD q]
    apply check_prime_power
    intro p k hp hk
    by_cases hm : p ∣ d
    · have hp' : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr
        ⟨hp,hm,(Nat.pos_of_dvd_of_pos hd hq).ne'⟩
      have ha := (at_prime hq hp _ _ _).mp (hv p (List.mem_cons_of_mem _ (by simpa using hp')))
      have hb := low_spec d x (Nat.mem_primeFactors.mpr ⟨hp,hm.trans hd,hq.ne'⟩)
      exact (ha.trans hb.symm).of_dvd (pow_dvd_pow _ ((hp.pow_dvd_iff_le_factorization hq.ne').mp hk))
    · have ha := (at_zero hq _ _ _).mp (hv 0 List.mem_cons_self)
      exact (ha.trans (outside_zero hq _ _).symm).of_dvd (beyond hp hm hk)

def liftPair (q d x y : ℕ) := (liftLow q d x + d*y) % q

theorem lift_eq (hq : 0 < q) (hd : d ∣ q) (x y : ℕ) :
    liftPair q d x y = pack q d x y := (agrees hq hd x).add_right _

end Frontier.Hybrid
