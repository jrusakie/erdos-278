import Frontier.Prescribe.Force

/-! A fixed family on which every simple graph of meetings can occur. -/
namespace Frontier.Prescribe
open Finset Orbit Menu
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [LinearOrder I]
variable {q : I × I → ℕ} {i j : I}

def incident (i : I) := (univ : Finset (I × I)).filter
  fun e => e.1 < e.2 ∧ (e.1 = i ∨ e.2 = i)
def base (q : I × I → ℕ) (i : I) := ∏ e ∈ incident i, q e

theorem positive (hq : ∀ e, (q e).Prime) (i : I) : 0 < base q i :=
  prod_pos fun e _ => (hq e).pos

theorem single (h : i < j) : (i,j) ∈ incident i ∧ (i,j) ∈ incident j := by simp [incident,h]

theorem shared (h : i < j) {e : I × I} (hi : e ∈ incident i) (hj : e ∈ incident j) :
    e = (i,j) := by
  obtain ⟨hl,hi⟩ := (mem_filter.mp hi).2
  obtain ⟨_,hj⟩ := (mem_filter.mp hj).2
  rcases hi with hi|hi <;> rcases hj with hj|hj
  · exact (h.ne (hi.symm.trans hj)).elim
  · exact Prod.ext hi hj
  · rw [hj,hi] at hl
    exact (h.not_ge hl.le).elim
  exact (h.ne (hi.symm.trans hj)).elim

theorem pair (hq : ∀ e, (q e).Prime) (hi : Function.Injective q) (h : i < j) :
    (base q i).gcd (base q j) = q (i,j) := by
  have hh : Nat.Coprime (∏ e ∈ (incident i).erase (i,j), q e)
      (∏ e ∈ (incident j).erase (i,j), q e) := by
    refine Nat.coprime_prod_left_iff.mpr fun e he => Nat.coprime_prod_right_iff.mpr fun f hf => ?_
    apply (Nat.coprime_primes (hq e) (hq f)).mpr
    apply hi.ne
    rintro rfl
    exact (mem_erase.mp he).1 (shared h (mem_of_mem_erase he) (mem_of_mem_erase hf))
  rw [base,base,← prod_erase_mul _ _ (single h).1,← prod_erase_mul _ _ (single h).2,
    Nat.gcd_mul_right,hh.gcd_eq_one]
  simp

def flag (G : I → I → Prop) (i : I) (e : I × I) :=
  if e.2 = i ∧ ¬ G e.1 e.2 then 1 else 0

def Shows (n : I → ℕ) (G : I → I → Prop) (a : I → ℤ) :=
  ∀ i j, i < j → (G i j ↔ a i ≡ a j [ZMOD (n i).gcd (n j)])

theorem realize (hq : ∀ e, (q e).Prime) (hi : Function.Injective q) (G : I → I → Prop) :
    ∃ a : I → ℤ, Shows (base q) G a := by
  let c (i) := Nat.chineseRemainderOfFinset (flag G i) q univ
    (fun e _ => (hq e).ne_zero)
    (fun e _ f _ he => (Nat.coprime_primes (hq e) (hq f)).mpr (hi.ne he))
  refine ⟨fun i => (c i).val,?_⟩
  intro i j h
  have ha := (c i).property (i,j) (mem_univ _)
  have hb := (c j).property (i,j) (mem_univ _)
  rw [pair hq hi h,Int.natCast_modEq_iff]
  have he : flag G i (i,j) ≡ flag G j (i,j) [MOD q (i,j)] ↔
      (c i).val ≡ (c j).val [MOD q (i,j)] :=
    ⟨fun ht => ha.trans (ht.trans hb.symm),fun ht => ha.symm.trans (ht.trans hb)⟩
  rw [← he]
  by_cases hg : G i j
  · simp [flag,hg,Nat.ModEq]
  simp [flag,hg,h.ne.symm,Nat.ModEq,Nat.mod_eq_of_lt (hq (i,j)).one_lt]

end
end Frontier.Prescribe
