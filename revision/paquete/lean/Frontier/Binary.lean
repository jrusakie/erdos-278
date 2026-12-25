import Frontier.Prices
import Mathlib.Data.Fintype.EquivFin

/-! A binary prefix removes repeated odd moduli without allowing a
better placement. Its cost comparison also works for arbitrary weights
on a residue divisor of the odd period. -/
namespace Frontier.Binary
open Finset
open scoped Classical
noncomputable section

def spine (j : ℕ) := 2 ^ (j+1)

theorem spine_dvd {j k : ℕ} (hj : j < k) : spine j ∣ 2^k := pow_dvd_pow _ hj

theorem survives (k : ℕ) (a : ℕ → ℕ) :
    ∃ y < 2 ^ k, avoids spine (range k) a y := by
  induction k with
  | zero => exact ⟨0,by decide,by simp [avoids]⟩
  | succ k ih =>
    obtain ⟨y,hy,ha⟩ := ih
    have hh : 0 < 2^k := Nat.two_pow_pos _
    have hl : y < spine k := by unfold spine; rw [pow_succ]; omega
    by_cases he : y % spine k = a k % spine k
    · have hlt : y + 2^k < spine k := by unfold spine; rw [pow_succ]; omega
      refine ⟨_,hlt,?_⟩
      intro i hi
      rcases lt_or_eq_of_le (mem_range_succ_iff.mp hi) with hi|rfl
      · rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (spine_dvd hi),
          Nat.add_zero, Nat.mod_mod]
        exact ha i (mem_range.mpr hi)
      · rw [← he,Nat.mod_eq_of_lt hlt,Nat.mod_eq_of_lt hl]
        omega
    · refine ⟨y,hl,?_⟩
      intro i hi
      rcases lt_or_eq_of_le (mem_range_succ_iff.mp hi) with hi|rfl
      · exact ha i (mem_range.mpr hi)
      · exact he

theorem centered (k x : ℕ) (ha : avoids spine (range k) (fun j => 2^j) x) :
    2^k ∣ x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh : 0 < 2^k := Nat.two_pow_pos _
    have hi := ih (fun i hi => ha i (mem_range_succ_iff.mpr (mem_range.mp hi).le))
    have he := ha k (mem_range_succ_iff.mpr le_rfl)
    have hl : 2^k < spine k := by unfold spine; rw [pow_succ]; omega
    rw [Nat.mod_eq_of_lt hl] at he
    have hm : 2^k ∣ x % spine k := (Nat.dvd_mod_iff (pow_dvd_pow 2 k.le_succ)).mpr hi
    have hlt := Nat.mod_lt x (hh.trans hl)
    obtain ⟨a,ha⟩ := hm
    rw [ha] at hlt he
    have h₀ : a < 2 := by
      apply Nat.lt_of_mul_lt_mul_left
      exact hlt.trans_eq (pow_succ 2 k)
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · exact Nat.dvd_of_mod_eq_zero (show x % spine k = 0 by simpa using ha)
    · exact (he (Nat.mul_one _)).elim

theorem one_slice {q : ℕ} (hq : 0 < q) (hodd : q.Coprime 2)
    (F : Vector) {k y : ℕ} (hy : y < 2^k) :
    (∑ x ∈ range (q*2^k), if x % 2^k = y then F (x % q) else 0) =
      ∑ x ∈ range q, F x := by
  have hc : q.Coprime (2^k) := hodd.pow_right k
  have he := fibre_product hq (Nat.two_pow_pos k) (one_dvd _)
    (show q.gcd (2^k) ∣ 1 by rw [hc.gcd_eq_one]) (show 0 < 1 by decide)
    F (fun a => if a = y then 1 else 0)
  rw [hc.lcm_eq_mul] at he
  simp only [project, Nat.mod_one, Nat.gcd_one_right, ↓reduceIte,
    sum_ite_eq', ite_eq_left (mem_range.mpr hy), mul_one] at he
  simpa only [mul_ite,mul_one,mul_zero] using he

variable {I : Type}

def lifted (n e : I → ℕ) : I ⊕ ℕ → ℕ :=
  Sum.elim (fun i => n i * spine (e i)) spine

theorem dominates {n e : I → ℕ} {s : Finset I} {d q k : ℕ}
    (hq : 0 < q) (hodd : q.Coprime 2) (hd : d ∣ q)
    (hn : ∀ i ∈ s, n i ∣ q) (b : I ⊕ ℕ → ℕ) (u : Vector) :
    observe n s q (fun x => u (x % d)) (b ∘ Sum.inl) ≤
    observe (lifted n e) (s.disjSum (range k)) (q*2^k) (fun x => u (x % d)) b := by
  obtain ⟨y,hy,ha⟩ := survives k (b ∘ Sum.inr)
  unfold observe
  rw [← one_slice hq hodd _ hy]
  apply sum_le_sum
  intro x _
  split
  · next hx =>
    split
    · next hs =>
      have he : avoids (lifted n e) (s.disjSum (range k)) b x := by
        intro j hj he
        rcases mem_disjSum.mp hj with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
        · exact hs i hi (((Nat.mod_modEq x q).of_dvd (hn i hi)).trans
            ((show x ≡ b (.inl i) [MOD n i * spine (e i)] from he).of_dvd
              (Nat.dvd_mul_right _ _)))
        · exact ha i hi ((hx ▸ (Nat.mod_modEq x (2^k)) : y ≡ x [MOD 2^k]).of_dvd
            (spine_dvd (mem_range.mp hi)) |>.trans he)
      simp only [ite_eq_left he,Nat.mod_mod_of_dvd _ hd,le_refl]
    · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem realizes {n e : I → ℕ} {s : Finset I} {d q k : ℕ}
    (hq : 0 < q) (hodd : q.Coprime 2) (hd : d ∣ q)
    (hn : ∀ i ∈ s, n i ∣ q) (he : ∀ i ∈ s, e i < k) (b : I → ℕ) (u : Vector) :
    ∃ b' : I ⊕ ℕ → ℕ,
    observe (lifted n e) (s.disjSum (range k)) (q*2^k) (fun x => u (x % d)) b' ≤
    observe n s q (fun x => u (x % d)) b := by
  let c := fun i => (Nat.chineseRemainder (hodd.pow_right k) (b i) 0).val
  let b' : I ⊕ ℕ → ℕ := Sum.elim c (fun j => 2^j)
  refine ⟨b',?_⟩
  unfold observe
  rw [← one_slice hq hodd _ (Nat.two_pow_pos k)]
  apply sum_le_sum
  intro x _
  split
  · next h =>
    have hz : x % 2^k = 0 := Nat.mod_eq_zero_of_dvd (centered k x
      (fun i hi => h (.inr i) (mem_disjSum.mpr (Or.inr ⟨i,hi,rfl⟩))))
    have hs : avoids n s b (x % q) := by
      intro i hi hm
      apply h (.inl i) (mem_disjSum.mpr (Or.inl ⟨i,hi,rfl⟩))
      have hc := (Nat.chineseRemainder (hodd.pow_right k) (b i) 0).property
      have hcop := (hodd.of_dvd_left (hn i hi)).pow_right (e i+1)
      apply (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      refine ⟨?_,?_⟩
      · rw [Nat.mod_mod_of_dvd _ (hn i hi)] at hm
        exact (show x ≡ b i [MOD n i] from hm).trans (hc.1.symm.of_dvd (hn i hi))
      · have hh : x ≡ 0 [MOD 2^k] := hz.trans (Nat.zero_mod _).symm
        exact (hh.trans hc.2.symm).of_dvd (spine_dvd (he i hi))
    simp only [ite_eq_left hz,ite_eq_left hs,Nat.mod_mod_of_dvd _ hd,le_refl]
  · exact Nat.zero_le _

end
end Frontier.Binary
