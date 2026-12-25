import Frontier.Prices

/-! Partial injections do not suffice in the abstract comparison of
integral profiles. The three arrays need not arise from one row set. -/
namespace Frontier.Counter
open Finset
open scoped Classical
noncomputable section

def four (a b c d : ℕ) : Vector
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => 0

def v := four 12 6 1 6
def u := four 24 0 24 0
def z := four 1 8 0 8
def w := four 0 1 3 2
def U : Set Vector := {u,z}

def first (j : Atom) := if j = (4,3) then 2 else 0
def second (j : Atom) := if j.1 = 4 then four 1 3 0 1 j.2 else j.2

theorem point (j : Atom) (h : j.1 ∣ 4 ∧ j.2 < j.1) :
    (0 ≡ j.2 [MOD j.1] → 0 ≡ first j [MOD j.1]) ∧
    (3 ≡ j.2 [MOD j.1] → 2 ≡ first j [MOD j.1] ∧ 1 ≡ second j [MOD j.1]) ∧
    (2 ≡ j.2 [MOD j.1] → 0 ≡ second j [MOD j.1]) ∧
    (1 ≡ j.2 [MOD j.1] → 3 ≡ second j [MOD j.1]) ∧
    (0 ≡ j.2 [MOD j.1] → 2 ≡ first j [MOD j.1] ∨ 1 ≡ second j [MOD j.1]) := by
  have hh : ∀ i r : Fin 5, i.val ∣ 4 → r.val < i.val →
      let a := (i.val,r.val)
      (0 ≡ r.val [MOD i.val] → 0 ≡ first a [MOD i.val]) ∧
      (3 ≡ r.val [MOD i.val] → 2 ≡ first a [MOD i.val] ∧ 1 ≡ second a [MOD i.val]) ∧
      (2 ≡ r.val [MOD i.val] → 0 ≡ second a [MOD i.val]) ∧
      (1 ≡ r.val [MOD i.val] → 3 ≡ second a [MOD i.val]) ∧
      (0 ≡ r.val [MOD i.val] → 2 ≡ first a [MOD i.val] ∨ 1 ≡ second a [MOD i.val]) := by decide
  have hi := Nat.le_of_dvd (by decide : 0 < 4) h.1
  exact hh ⟨j.1,by omega⟩ ⟨j.2,by omega⟩ h.1 h.2

end
end Frontier.Counter
