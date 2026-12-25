import Frontier.Prices
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.GCD.BigOperators

/-! A finite grid on fresh primes, with a distinguished interface d
which need not be prime. -/
namespace Frontier.Grid
open Finset
open scoped Classical
noncomputable section

variable {C : Type} [DecidableEq C] [Fintype C] {P d : ℕ}

structure Fresh (P : ℕ) (p : C → ℕ) : Prop where
  pos : ∀ i, 0 < p i
  pair : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)
  away : ∀ i, Nat.Coprime P (p i)

omit [DecidableEq C] in
theorem fresh_primes (hP : 0 < P) (h : C → ℕ) :
    ∃ p : C → ℕ, Fresh P p ∧ ∀ i, h i ≤ p i := by
  let k := P + 1 + univ.sup h
  let e := Fintype.equivFin C
  let p := fun i => Nat.nth Nat.Prime (k + (e i).val)
  have hp (i : C) : (p i).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hlarge (i : C) : k ≤ p i :=
    le_trans (Nat.le_add_right k (e i).val)
      ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le _)
  refine ⟨p,⟨fun i => (hp i).pos, ?_, ?_⟩, ?_⟩
  · intro i j hij
    apply (Nat.coprime_primes (hp i) (hp j)).mpr
    intro he
    exact hij (e.injective (Fin.ext (Nat.add_left_cancel
      ((Nat.nth_injective Nat.infinite_setOfPred_prime) he))))
  · intro i
    apply Nat.Coprime.symm
    apply (hp i).coprime_iff_not_dvd.mpr
    intro hd
    have := (hlarge i).trans (Nat.le_of_dvd hP hd)
    unfold k at this
    omega
  · intro i
    exact (le_sup (s := univ) (f := h) (mem_univ i)).trans
      ((Nat.le_add_left _ _).trans (hlarge i))

variable {p : C → ℕ}

def volume (p : C → ℕ) (d : ℕ) := d * ∏ i, p i

def box (h : C → ℕ) : Finset (C → ℕ) := Fintype.piFinset (fun i => range (h i))

def decode (p : C → ℕ) (d x : ℕ) := (x % d, fun i => x % p i)

omit [DecidableEq C] in
theorem Fresh.volume_pos (hp : Fresh P p) (hd : 0 < d) : 0 < volume p d :=
  Nat.mul_pos hd (Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr (fun i _ => (hp.pos i).ne')))

omit [DecidableEq C] in
theorem Fresh.shared (hp : Fresh P p) (hd : d ∣ P) : P.gcd (volume p d) = d := by
  have hc : Nat.Coprime (∏ i, p i) P :=
    (Nat.Coprime.prod_right (fun i _ => hp.away i)).symm
  rw [volume,Nat.gcd_comm,Nat.mul_comm,hc.gcd_mul_left_cancel,Nat.gcd_eq_left hd]

omit [Fintype C] in
theorem Fresh.joint (hp : Fresh P p) (s : Finset C) (x y : ℕ) :
    x ≡ y [MOD ∏ i ∈ s, p i] ↔ ∀ i ∈ s, x ≡ y [MOD p i] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | @insert i s hi ih =>
    have hc : (p i).Coprime (∏ j ∈ s, p j) := Nat.Coprime.prod_right fun j hj =>
      hp.pair i j (fun he => hi (he ▸ hj))
    rw [prod_insert hi, ← Nat.modEq_and_modEq_iff_modEq_mul hc, ih, forall_mem_insert]

omit [Fintype C] in
theorem Fresh.partial (hp : Fresh P p) (hd : d ∣ P) (s : Finset C) (x y : ℕ) :
    x ≡ y [MOD d * ∏ i ∈ s, p i] ↔ x ≡ y [MOD d] ∧ ∀ i ∈ s, x ≡ y [MOD p i] := by
  have hc : d.Coprime (∏ j ∈ s, p j) :=
    Nat.Coprime.prod_right (fun j _ => (hp.away j).of_dvd_left hd)
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hc, hp.joint]

theorem Fresh.bij (hp : Fresh P p) (hP : 0 < P) (hd : d ∣ P) :
    Set.BijOn (decode p d) (↑(range (volume p d))) (↑(range d ×ˢ box p)) := by
  have hto : Set.MapsTo (decode p d) (↑(range (volume p d))) (↑(range d ×ˢ box p)) := by
    intro x _
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_dvd_of_pos hd hP)),
      Fintype.mem_piFinset.mpr (fun i => mem_range.mpr (Nat.mod_lt x (hp.pos i)))⟩
  have hi : Set.InjOn (decode p d) (↑(range (volume p d))) := by
    intro x hx y hy he
    have hxy := (hp.partial hd univ x y).mpr
      ⟨congrArg Prod.fst he, fun i _ => congrFun (congrArg Prod.snd he) i⟩
    exact hxy.eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  exact ⟨hto,hi,surjOn_of_injOn_of_card_le _ hto hi (by simp [box,volume])⟩

theorem Fresh.sum (hp : Fresh P p) (hP : 0 < P) (hd : d ∣ P) (F : ℕ → (C → ℕ) → ℕ) :
    (∑ x ∈ range (volume p d), F (x % d) (fun i => x % p i)) =
    ∑ y ∈ range d, ∑ z ∈ box p, F y z := by
  rw [← sum_product']
  have he := hp.bij hP hd
  exact sum_nbij _ (fun x hx => he.1 hx) he.2.1 he.2.2 (fun _ _ => rfl)

end
end Frontier.Grid
