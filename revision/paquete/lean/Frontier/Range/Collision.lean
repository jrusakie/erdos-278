import Frontier.Arithmetic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Prod

/-! A difference of h-bit integers is erased by primes in at most
h disjoint bundles. This is a counting argument, not a random oracle. -/
namespace Frontier.Range
open Finset
open scoped Classical
noncomputable section

theorem divisor_count {x h : ℕ} (hx : 0 < x) (hh : x ≤ 2^h) :
    x.primeFactors.card ≤ h := by
  have he : 2^x.primeFactors.card ≤ 2^h := by
    calc
      _ = ∏ _ ∈ x.primeFactors, (2:ℕ) := (prod_const _).symm
      _ ≤ ∏ p ∈ x.primeFactors, p :=
        prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ x := Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd x)
      _ ≤ 2^h := hh
  by_contra! h
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) h).not_ge he

variable {B J : Type*} [Fintype B] {p : B × J → ℕ} {u v h : ℕ}

def ties (p : B × J → ℕ) (u v : ℕ) :=
  univ.filter (fun b => ∃ j, u ≡ v [MOD p (b,j)])

theorem ties_lt (hp : ∀ i, (p i).Prime) (hu : Function.Injective p)
    (hlt : u < v) (hv : v ≤ 2^h) : (ties p u v).card ≤ h := by
  let S := ties p u v
  have hh (b : ↥S) : ∃ j, u ≡ v [MOD p (b.val,j)] := (mem_filter.mp b.property).2
  choose j hj using hh
  let f (b : ↥S) := p (b.val,j b)
  have he (b) : f b ∈ (v-u).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp _,(Nat.modEq_iff_dvd' hlt.le).mp (hj b),by omega⟩
  let g (b : ↥S) : ↥(v-u).primeFactors := ⟨f b,he b⟩
  have hi : Function.Injective g := fun x y hxy =>
    Subtype.ext (congrArg Prod.fst (hu (congrArg Subtype.val hxy)))
  have ht := Fintype.card_le_of_injective g hi
  rw [Fintype.card_coe,Fintype.card_coe] at ht
  exact ht.trans (divisor_count (by omega) ((Nat.sub_le _ _).trans hv))

theorem ties_bound (hp : ∀ i, (p i).Prime) (hu : Function.Injective p)
    (hne : u ≠ v) (hu' : u ≤ 2^h) (hv : v ≤ 2^h) : (ties p u v).card ≤ h := by
  rcases Nat.lt_or_gt_of_ne hne with hl|hl
  · exact ties_lt hp hu hl hv
  have he : ties p u v = ties p v u := by
    ext b
    simp only [ties,mem_filter,mem_univ,true_and]
    exact exists_congr fun j => ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩
  rw [he]
  exact ties_lt hp hu hl hu'

end
end Frontier.Range
