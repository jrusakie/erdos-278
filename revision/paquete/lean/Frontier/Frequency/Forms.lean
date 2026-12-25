import Frontier.Frequency.System

/-! All the equations and inequalities are homogeneous linear forms. -/
namespace Frontier.Frequency
open Finset Menu Rays Tariff Separation
open scoped Classical
noncomputable section
variable {d e f p q D : ℕ} {u v z : Vector} {L R S : Finset Vector}
variable {I : Type*} {n a b : I → ℕ} {s t : Finset I}
theorem encoded (x : Input e L) :
    Checks (data x) (coeff x) ↔ 0 < x none ∧ ∀ l, row l x ≤ 0 := by
  constructor
  · rintro ⟨hp,ha,hb,hc⟩
    refine ⟨hp,?_⟩
    rintro (⟨a,b⟩|⟨i,t⟩)
    · have h : equal a x = 0 := by
        rcases a with ⟨i,j⟩|i
        · rw [equal,ha]
          exact sub_self _
        rw [equal,hb]
        exact sub_self _
      simp [row,h]
    rw [row,sub_nonpos,Int.ofNat_le]
    exact hc i t
  rintro ⟨hp,h⟩
  have he (a) : equal a x = 0 := by
    have ha := h (.inl (a,true))
    have hb := h (.inl (a,false))
    simp [row] at ha hb
    omega
  refine ⟨hp,?_,?_,?_⟩
  · intro i j
    have ha := he (.inl (i,j))
    rw [equal,sub_eq_zero,Int.ofNat_inj] at ha
    exact ha
  · intro i
    have hb := he (.inr i)
    rw [equal,sub_eq_zero,Int.ofNat_inj] at hb
    exact hb
  intro i t
  have hc := h (.inr (i,t))
  rw [row,sub_nonpos,Int.ofNat_le] at hc
  exact hc

theorem form_equal (l : Equation e L) : Form (equal l) := by
  intro m k x y
  rcases l with ⟨i,j⟩|i
  · have hh := change Prod.snd j.val m k ((data x).2 i) ((data y).2 i)
    rw [equal,equal,equal]
    dsimp only at hh
    erw [hh]
    simp only [mix]
    push_cast
    ring
  simp only [equal,coeff,mix,sum_add_distrib,← mul_sum]
  push_cast
  ring

theorem form_row (l : Constraint e L) : Form (row l) := by
  intro m k x y
  rcases l with ⟨a,b⟩|⟨i,t⟩
  · cases b <;> simp only [row,form_equal a m k x y,ite_true,Bool.false_eq_true,
      ite_false]
    ring
  have h (z : ℕ) :
      view ((data (mix m k x y)).2 i.1) i.2.val z =
        mix m k (view ((data x).2 i.1) i.2.val) (view ((data y).2 i.1) i.2.val) z :=
    change i.2.val z m k ((data x).2 i.1) ((data y).2 i.1)
  have hc := cost e Prod.snd t.val m k (view ((data x).2 i.1) i.2.val)
    (view ((data y).2 i.1) i.2.val)
  rw [row,row,row,funext h]
  unfold column
  dsimp only at hc
  rw [hc]
  simp only [coeff,mix,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  push_cast
  ring

end
end Frontier.Frequency
