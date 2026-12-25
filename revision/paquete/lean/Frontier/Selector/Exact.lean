import Frontier.Selector.Lower
import Mathlib.Tactic.Ring

/-! Exactness from an integral gap. No limits or rounding of an
approximation to the answer for the original instance are used. -/
namespace Frontier.Grid
open Finset
open scoped Classical
noncomputable section

theorem integral_gap (n C L : ℕ) :
    ∃ r : ℕ, L ≤ r ∧ 0 < r ∧ (r+1)^n * C < r^n * (C+1) := by
  induction n generalizing C L with
  | zero => exact ⟨L+1,by omega,by omega,by simp⟩
  | succ n ih =>
    obtain ⟨r,hr,hp,hh⟩ := ih (2*C+1) (L+2*C)
    have h : (r+1) * (2*C) ≤ r * (2*C+1) := by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
      omega
    refine ⟨r,by omega,hp,?_⟩
    apply Nat.lt_of_mul_lt_mul_left (a := 2)
    calc
      _ = (r+1)^n * ((r+1) * (2*C)) := by ring
      _ ≤ (r+1)^n * (r * (2*C+1)) := Nat.mul_le_mul_left _ h
      _ = r * ((r+1)^n * (2*C+1)) := by ring
      _ < r * (r^n * (2*C+1+1)) := Nat.mul_lt_mul_of_pos_left hh hp
      _ = _ := by ring

namespace Scheme
variable {F : Scheme} {A : ℕ}

theorem factor_split (F : Scheme) (A b : ℕ) :
    F.factor (3*A*b) b = (3*A)^(F.m-1) * b^(F.m-1+F.V.card) := by
  rw [factor, mul_pow, pow_add, Nat.mul_assoc]

theorem Scale.bound (h : F.Scale A) (hm : 0 < F.m) {C : ℕ}
    (hC : 3^(F.m-1) * (F.r+1)^(F.m-1+F.V.card) * C < A) :
    F.factor F.q (F.r+1) * C < A^F.m := by
  rw [h.eq,F.factor_split,mul_pow]
  calc
    _ = A^(F.m-1) * (3^(F.m-1) * (F.r+1)^(F.m-1+F.V.card) * C) := by ring
    _ < A^(F.m-1)*A := Nat.mul_lt_mul_of_pos_left hC (pow_pos h.pos _)
    _ = A^F.m := by rw [← pow_succ,Nat.sub_add_cancel hm]

theorem Scale.recover (h : F.Scale A) {C M : ℕ}
    (hg : (F.r+1)^(F.m-1+F.V.card) * C < F.r^(F.m-1+F.V.card) * (C+1))
    (hM : F.factor (3*A*F.r) F.r * M ≤ F.factor F.q (F.r+1) * C) : M ≤ C := by
  by_contra! hlt
  rw [h.eq,F.factor_split,F.factor_split,Nat.mul_assoc,Nat.mul_assoc] at hM
  have hh := Nat.mul_lt_mul_of_pos_left
    (hg.trans_le (Nat.mul_le_mul_left _ hlt))
    (pow_pos (Nat.mul_pos (show 0 < 3 by decide) h.pos) (F.m-1))
  exact (not_lt_of_ge hM) hh

end Scheme

theorem lists_realize {U : Set Vector} {v : Vector} {d P : ℕ} (hP : 0 < P) (hd : d ∣ P)
    (ht : ProbeLe P d U v) : PriceLe d U v := by
  intro m T hT
  have hd0 := Nat.pos_of_dvd_of_pos hd hP
  by_cases hm : m = 0
  · obtain ⟨u,hu,_⟩ := ht Unit (fun _ => 1) ∅ d hd0 (Nat.gcd_eq_right hd) (fun ho => ho.of_dvd_left hd)
      (by simp) (fun _ => 0)
    exact ⟨u,hu,Prod.snd,by simp [invoice,hm]⟩
  let V := (range m).biUnion T
  have hV : Legal d V := by
    intro j hj
    obtain ⟨i,hi,hij⟩ := mem_biUnion.mp hj
    exact hT i (mem_range.mp hi) j hij
  have hs : ∀ t < m, T t ⊆ V := fun t ht j hj =>
    mem_biUnion.mpr ⟨t,mem_range.mpr ht,hj⟩
  let C := invoice d v Prod.snd m T
  obtain ⟨r,_,hr,hg⟩ := integral_gap (m-1+V.card) C 0
  let A := 3^(m-1) * (r+1)^(m-1+V.card) * C + V.card*r + 1
  let F : Scheme := ⟨m,V,T,3*A*(r+1),r⟩
  have ha : F.Scale A :=
    ⟨Nat.succ_pos _,show V.card*r ≤ A by unfold A; omega,hr,rfl⟩
  have hm' := Nat.pos_of_ne_zero hm
  obtain ⟨u,hu,D,a,hD,hcost⟩ := Board.transfer hP hd ht (F.fits hV) F.sizes F.reference
    (F.ink_lt hd0 hV) (F.tile_lt hm' ((Nat.zero_le _).trans_lt ha.large))
  have hs' := hcost.trans (F.upper hs d v)
  have hc : F.factor F.q (F.r+1) * C < A^F.m :=
    ha.bound hm' (by change 3^(m-1) * (r+1)^(m-1+V.card) * C < A; unfold A; omega)
  have hh := Scheme.lower ha hD (hs'.trans_lt hc)
  exact ⟨u,hu,F.extracted a,ha.recover hg (hh.trans hs')⟩

end
end Frontier.Grid

namespace Frontier

/-- All arithmetic tails with freely chosen labels versus weighted
finite tests on the interface alone. Indexed repetitions are allowed. -/
theorem tails_iff {U : Set Vector} {v : Vector} {d P : ℕ} (hP : 0 < P) (hd : d ∣ P) :
    TailLe P d U v ↔ PriceLe d U v :=
  ⟨fun h => Grid.lists_realize hP hd h.probe, PriceLe.tail⟩

end Frontier
