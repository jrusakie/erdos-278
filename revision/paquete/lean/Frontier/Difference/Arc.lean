import Frontier.Glue.Walk

/-! A class of admissible differences, or the empty set. All
operations below are executable. Only the proofs quantify over labels. -/
namespace Frontier.Difference
open Glue
variable {V : Type*}

structure Link where
  period : ℕ
  offset : ℕ
  pos : 0 < period

abbrev Rule := Option Link

def whole : Rule := some ⟨1,0,by decide⟩

def Allows (a : Rule) (x y : ℕ) : Prop :=
  match a with
  | none => False
  | some p => x + p.offset ≡ y [MOD p.period]

theorem any (x y : ℕ) : Allows whole x y := Nat.modEq_one

def flip (a : Rule) : Rule :=
  a.map fun p => ⟨p.period,opposite p.period p.offset,p.pos⟩

theorem turn (a : Rule) (x y : ℕ) : Allows (flip a) x y ↔ Allows a y x := by
  cases a with
  | none => rfl
  | some p => exact ⟨forwards p.pos,backwards p.pos⟩

def meet (a b : Rule) : Rule :=
  match a,b with
  | some p,some q =>
    if h : p.offset ≡ q.offset [MOD p.period.gcd q.period] then
      some ⟨p.period.lcm q.period,(Nat.chineseRemainder' h).val,Nat.lcm_pos p.pos q.pos⟩
    else none
  | _,_ => none

theorem both (a b : Rule) (x y : ℕ) :
    Allows (meet a b) x y ↔ Allows a x y ∧ Allows b x y := by
  cases a with
  | none => cases b <;> simp [meet,Allows]
  | some p =>
    cases b with
    | none => simp [meet,Allows]
    | some q =>
      simp only [meet]
      split
      · next h =>
        have ⟨h₁,h₂⟩ := (Nat.chineseRemainder' h).property
        simp only [Allows]
        constructor
        · intro hu
          exact ⟨(h₁.symm.add_left x).trans (hu.of_dvd (Nat.dvd_lcm_left _ _)),
            (h₂.symm.add_left x).trans (hu.of_dvd (Nat.dvd_lcm_right _ _))⟩
        · rintro ⟨hl,hr⟩
          exact Nat.mod_lcm ((h₁.add_left x).trans hl) ((h₂.add_left x).trans hr)
      · next h =>
        simp only [Allows,false_iff]
        rintro ⟨hl,hr⟩
        apply h
        exact Nat.ModEq.add_left_cancel' x ((hl.of_dvd (Nat.gcd_dvd_left _ _)).trans
          (hr.of_dvd (Nat.gcd_dvd_right _ _)).symm)

def checkLoop : Rule → Bool
  | none => false
  | some p => decide (p.offset ≡ 0 [MOD p.period])

theorem loop_iff (a : Rule) (x : ℕ) : checkLoop a = true ↔ Allows a x x := by
  cases a with
  | none => simp [checkLoop,Allows]
  | some p =>
    simp only [checkLoop,decide_eq_true_eq,Allows]
    exact ⟨fun h => by simpa only [add_zero] using h.add_left x,
      fun h => Nat.ModEq.add_left_cancel' x (by simpa only [add_zero] using h)⟩

end Frontier.Difference
