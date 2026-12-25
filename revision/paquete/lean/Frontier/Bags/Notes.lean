import Frontier.Bags.Word

/-! A position and a column of letters per ordered pair suffice.
Every code is decoded to actual labels, including inconsistent
guesses, which need not be discarded. -/
namespace Frontier.Bags
open Finset Sieve
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c : I → ℕ} {S A B U V : Finset I}
variable {F K : Finset (Finset I)} {i j : I} {d r p q t h w : ℕ}
abbrev Notes (I : Type*) (r h : ℕ) := I × I → Fin (h+1) × (I → Fin (r+1))

def record (hp : 0 < p) (hr : p ≤ r) (h : ℕ) (a : I → ℕ) : Notes I r h :=
  fun e =>
    let t := first p h (a e.1) (a e.2)
    (⟨t,Nat.lt_succ_iff.mpr (first_le _ _ _ _)⟩,
      fun i => ⟨letter p t (a i),Nat.lt_succ_of_lt ((Nat.mod_lt _ hp).trans_le hr)⟩)

variable [Fintype I]

def notesAt (z : Notes I r h) (t : ℕ) :=
  univ.filter fun e => (z e).1.val = t

def symbol (p : ℕ) (z : Notes I r h) (i : I) (t : ℕ) :=
  (notesAt z t).sup fun e => ((z e).2 i).val % p

theorem captured (hp : 0 < p) (hr : p ≤ r) (a : I → ℕ) (i : I)
    (hz : (notesAt (record hp hr h a) t).Nonempty) :
    symbol p (record hp hr h a) i t = letter p t (a i) := by
  let z := record hp hr h a
  have he (e) (hu : e ∈ notesAt z t) : ((z e).2 i).val % p = letter p t (a i) := by
    have hh : first p h (a e.1) (a e.2) = t := (mem_filter.mp hu).2
    change letter p (first p h (a e.1) (a e.2)) (a i) % p = _
    rw [hh,Nat.mod_eq_of_lt (show letter p t (a i) < p from Nat.mod_lt _ hp)]
  obtain ⟨e,hu⟩ := hz
  exact le_antisymm (Finset.sup_le fun q hq => (he q hq).le)
    ((he e hu).ge.trans (le_sup (s:=notesAt z t) (f:=fun f => ((z f).2 i).val % p) hu))

def value (p : ℕ) (z : Notes I r h) (i : I) := word p (symbol p z i) h

theorem reads (hp : 0 < p) (hr : p ≤ r) (a : I → ℕ) (i : I) (ht : t < h) :
    letter p t (value p (record hp hr h a) i) =
      if (notesAt (record hp hr h a) t).Nonempty then letter p t (a i) else 0 := by
  have hh (k) : symbol p (record hp hr h a) i k < p := by
    by_cases hz : (notesAt (record hp hr h a) k).Nonempty
    · rw [captured hp hr a i hz]; exact Nat.mod_lt _ hp
    rw [symbol,not_nonempty_iff_eq_empty.mp hz,sup_empty]
    exact hp
  rw [value,digit hp hh ht]
  split
  next hz => exact captured hp hr a i hz
  next hz =>
    rw [symbol,not_nonempty_iff_eq_empty.mp hz,sup_empty]
    rfl

theorem faithful (hp : 0 < p) (hr : p ≤ r) (a : I → ℕ) (i j : I) (ht : t ≤ h) :
    a i ≡ a j [MOD p^t] ↔
      value p (record hp hr h a) i ≡ value p (record hp hr h a) j [MOD p^t] := by
  induction t with
  | zero => simp [Nat.ModEq,Nat.mod_one]
  | succ t ih =>
    rw [successive hp,successive hp,← ih (by omega),reads hp hr a i ht,reads hp hr a j ht]
    refine and_congr_right (fun hl => ?_)
    by_cases hz : (notesAt (record hp hr h a) t).Nonempty
    · rw [ite_eq_left hz,ite_eq_left hz]
    rw [ite_eq_right hz,ite_eq_right hz]
    refine iff_of_true ?_ rfl
    by_contra ht'
    exact hz ⟨(i,j),mem_filter.mpr ⟨mem_univ _,detects ht hl
      (fun hh => ht' ((successive hp _ _ _).mp hh).2)⟩⟩

end
end Frontier.Bags
