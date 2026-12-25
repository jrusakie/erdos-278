import Frontier.Difference.Arc

/-! Drop one variable z. Two conditions imposed at z are compatible
exactly when the old endpoints satisfy one difference congruence. -/
namespace Frontier.Difference
open Glue
variable {V : Type*}

def via (a b : Rule) : Rule :=
  match a,b with
  | some p,some q =>
    some ⟨p.period.gcd q.period,opposite p.period p.offset + q.offset,
      Nat.gcd_pos_of_pos_left _ p.pos⟩
  | _,_ => none

theorem pivot (a b : Rule) (x y : ℕ) :
    Allows (via a b) x y ↔ ∃ z, Allows a z x ∧ Allows b z y := by
  cases a with
  | none => cases b <;> simp [via,Allows]
  | some p =>
    cases b with
    | none => simp [via,Allows]
    | some q =>
      simp only [via,Allows]
      rw [← Nat.add_assoc]
      constructor
      · intro h
        have hg : x + opposite p.period p.offset ≡ y + opposite q.period q.offset
            [MOD p.period.gcd q.period] := by
          apply Nat.ModEq.add_right_cancel' q.offset
          rw [Nat.add_assoc y, Nat.add_comm (opposite _ _) q.offset]
          have hc := (cancels q.pos q.offset).of_dvd (Nat.gcd_dvd_right p.period q.period)
          exact h.trans (by simpa only [add_zero] using hc.symm.add_left y)
        obtain ⟨z,hx,hy⟩ := Nat.chineseRemainder' hg
        exact ⟨z,forwards p.pos hx.symm,forwards q.pos hy.symm⟩
      · rintro ⟨z,hx,hy⟩
        exact (((backwards p.pos hx).of_dvd (Nat.gcd_dvd_left _ _)).add_right _).trans
          (hy.of_dvd (Nat.gcd_dvd_right _ _))

abbrev System (V : Type*) := V → V → Rule

def Subsystem (W : System V) (l : List V) (f : V → ℕ) :=
  ∀ i ∈ l, ∀ j ∈ l, Allows (W i j) (f i) (f j)

def Mirrors (W : System V) :=
  ∀ i j x y, Allows (W i j) x y ↔ Allows (W j i) y x

def reduce (W : System V) (k : V) : System V :=
  fun i j => meet (W i j) (via (W k i) (W k j))

theorem reduction (W : System V) (k i j : V) (x y : ℕ) :
    Allows (reduce W k i j) x y ↔
      Allows (W i j) x y ∧ ∃ z, Allows (W k i) z x ∧ Allows (W k j) z y := by
  rw [reduce,both,pivot]

variable {W : System V} {k : V} {l : List V} {f : V → ℕ}

theorem symmetric (h : Mirrors W) (k : V) : Mirrors (reduce W k) := by
  intro i j x y
  rw [reduction,reduction,h i j]
  exact and_congr_right (fun _ => exists_congr fun z => and_comm)

theorem contract (h : Subsystem W (k :: l) f) :
    checkLoop (W k k) = true ∧ Subsystem (reduce W k) l f := by
  have hk := List.mem_cons_self (a := k) (l := l)
  refine ⟨(loop_iff _ _).mpr (h _ hk _ hk),?_⟩
  intro i hi j hj
  have hu := List.mem_cons_of_mem k hi
  have hv := List.mem_cons_of_mem k hj
  exact (reduction _ _ _ _ _ _).mpr ⟨h i hu j hv, f k,h k hk _ hu,h k hk _ hv⟩

end Frontier.Difference
