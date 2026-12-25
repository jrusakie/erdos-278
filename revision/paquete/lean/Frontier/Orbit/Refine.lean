import Frontier.Orbit.Partition

/-! Characterizing the possible chains of partitions by successive
refinements. There is no label choice across different primes. -/
namespace Frontier.Orbit
open Finset
open scoped Classical
noncomputable section
variable {I : Type*} {n a b : I → ℕ} {s : Finset I} {d : ℕ}
variable {p k : ℕ} {F : Layers I}

def Split (n : I → ℕ) (s : Finset I) (d p : ℕ) (F : Layers I) :=
  (∀ i j, F 0 i j ↔ i ∈ s ∧ j ∈ s) ∧
  ∀ k, ∃ c : I → Fin p, ∀ i j, F (k+1) i j ↔ active n s d p (k+1) i ∧
    active n s d p (k+1) j ∧ F k i j ∧ c i = c j

theorem lower {i : I} (h : active n s d p (k+1) i) : active n s d p k i :=
  ⟨h.1,(pow_dvd_pow p (Nat.le_succ k)).trans h.2⟩

theorem digit (x y m p : ℕ) :
    x ≡ y [MOD m*p] ↔ x ≡ y [MOD m] ∧ x / m % p = y / m % p := by
  constructor
  · intro h
    refine ⟨h.of_dvd (dvd_mul_right _ _),?_⟩
    rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self]
    exact congrArg (· / m) h
  rintro ⟨h,h'⟩
  rw [Nat.ModEq,Nat.mod_mul,Nat.mod_mul,h',show x%m = y%m from h]

theorem realized (hp : 0 < p) (a : I → ℕ) : Split n s d p (branch n s d p a) := by
  constructor
  · intro i j
    simp [active,branch,Nat.modEq_one]
  intro k
  refine ⟨fun i => ⟨a i / p^k % p,Nat.mod_lt _ hp⟩,fun i j => ?_⟩
  unfold branch
  refine and_congr_right fun hi => and_congr_right fun hj => ?_
  rw [pow_succ,digit]
  simp only [lower hi,lower hj,true_and,Fin.mk.injEq]

def digits (c : ℕ → I → Fin p) (i : I) : ℕ → ℕ
  | 0 => 0
  | k+1 => digits c i k + p^k * (c k i).val

theorem small (c : ℕ → I → Fin p) (i : I) (k : ℕ) :
    digits c i k < p^k := by
  induction k with
  | zero => simp [digits]
  | succ k ih =>
    rw [digits,pow_succ]
    have he := Nat.mul_le_mul_left (p^k) (c k i).isLt
    rw [Nat.mul_succ] at he
    omega

theorem low_digits (c : ℕ → I → Fin p) (i : I) {m : ℕ} (hm : k ≤ m) :
    digits c i m ≡ digits c i k [MOD p^k] := by
  induction m, hm using Nat.le_induction with
  | base => exact Nat.ModEq.refl _
  | succ m hm ih =>
    have h : digits c i (m+1) ≡ digits c i m [MOD p^m] := by
      rw [digits,Nat.ModEq,Nat.add_mul_mod_self_left]
    exact (h.of_dvd (pow_dvd_pow _ hm)).trans ih

theorem undo (hp : 0 < p) (c : ℕ → I → Fin p) (i j : I) :
    digits c i (k+1) = digits c j (k+1) ↔ digits c i k = digits c j k ∧ c k i = c k j := by
  constructor
  · intro he
    have hh := (low_digits c i (Nat.le_succ k)).symm.trans
      ((show digits c i (k+1) ≡ digits c j (k+1) [MOD p^k] by rw [he]).trans
        (low_digits c j (Nat.le_succ k)))
    have hh' := hh.eq_of_lt_of_lt (small c _ _) (small c _ _)
    rw [digits,digits,hh'] at he
    exact ⟨hh',Fin.ext (Nat.eq_of_mul_eq_mul_left (pow_pos hp _) (Nat.add_left_cancel he))⟩
  rintro ⟨hx,hy⟩
  rw [digits,digits,hx,hy]

theorem split_iff (h : Private n s d) (hp : p.Prime) :
    F ∈ palette n s d p ↔ Split n s d p F := by
  constructor
  · intro he
    obtain ⟨x,_,rfl⟩ := mem_image.mp he
    exact realized hp.pos _
  rintro ⟨hz,hs⟩
  choose c hc using hs
  have he (k i j) : F k i j ↔ active n s d p k i ∧ active n s d p k j ∧
      digits c i k = digits c j k := by
    induction k with
    | zero => simp [hz,active,digits]
    | succ k ih =>
      rw [hc,ih,undo hp.pos]
      exact and_congr_right fun hi => and_congr_right fun hj => by
        simp only [lower hi,lower hj,true_and]
  let a := fun i => digits c i (d.factorization p)
  have hh : F = branch n s d p a := by
    funext k i j
    apply propext
    rw [he]
    refine and_congr_right fun hi => and_congr_right fun _ => ?_
    have hl := (hp.pow_dvd_iff_le_factorization h.dpos.ne').mp
      (hi.2.trans (Nat.gcd_dvd_right _ _))
    have hx := low_digits c i hl
    have hy := low_digits c j hl
    exact ⟨fun hf => hx.trans (by rw [hf]; exact hy.symm),
      fun hf => (hx.symm.trans (hf.trans hy)).eq_of_lt_of_lt (small c _ _) (small c _ _)⟩
  rw [hh]
  exact in_palette h _ _

end
end Frontier.Orbit
