import Frontier.Glue.Criteria

/-! Any two of the cells 0,3,10 at the cut 105 can be covered.
All three cannot, even if every residue may be changed. -/
namespace Frontier.Glue.Triangle
open Finset

def rows := ({6,10,14} : Finset ℕ)
def n (i : ℕ) := max i 1

def freeAt (a : ℕ → ℕ) (y : ℕ) :=
  if y%6 = a 6%6 ∨ y%10 = a 10%10 ∨ y%14 = a 14%14 then 0 else 1

def two (a : ℕ → ℕ) (x : ℕ) := freeAt a x + freeAt a (105+x)

theorem at_point (a : ℕ → ℕ) (x : ℕ) : free n rows a x = freeAt a x := by
  unfold free freeAt
  by_cases hh : avoids n rows a x
  · rw [ite_eq_left hh,ite_eq_right]
    simpa [rows,avoids,n] using hh
  · rw [ite_eq_right hh,ite_eq_left]
    simp [rows,avoids,n] at hh
    tauto

theorem on_fibre (a : ℕ → ℕ) {x : ℕ} (hx : x < 105) :
    profile n rows 105 a x = two a x := by
  rw [profile,project,show spanOf n rows = 105+105 by decide +kernel,sum_range_add]
  have sum (k : ℕ) (hk : k % 105 = 0) :
      (∑ y ∈ range 105, if (k+y)%105=x then free n rows a (k+y) else 0) =
        freeAt a (k+x) := by
    trans ∑ y ∈ range 105, if y=x then free n rows a (k+y) else 0
    · apply sum_congr rfl
      intro y hy
      rw [Nat.add_mod,hk,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (mem_range.mp hy)]
    · rw [sum_ite_eq',ite_eq_left (mem_range.mpr hx),at_point]
  have zero := sum 0 rfl
  simp only [zero_add] at zero
  rw [zero,sum 105 (by decide),two]

def test (a : ℕ → ℕ) (u v w : ℕ) :=
  profile n rows 105 a 0 = u ∧ profile n rows 105 a 3 = v ∧ profile n rows 105 a 10 = w

def marks (u v w i : ℕ) := if i=6 then u else if i=10 then v else w

theorem meet_two :
    test (marks 0 5 3) 0 0 1 ∧ test (marks 3 0 3) 0 1 0 ∧ test (marks 3 5 10) 1 0 0 := by
  simp only [test,on_fibre _ (by decide : 0 < 105),on_fibre _ (by decide : 3 < 105),
    on_fibre _ (by decide : 10 < 105)]
  decide +kernel

theorem impossible (a : ℕ → ℕ) : ¬ test a 0 0 0 := by
  simp only [test,on_fibre _ (by decide : 0 < 105),on_fibre _ (by decide : 3 < 105),
    on_fibre _ (by decide : 10 < 105),two,Nat.add_eq_zero_iff,freeAt,ite_eq_left_iff]
  norm_num
  omega

end Frontier.Glue.Triangle
