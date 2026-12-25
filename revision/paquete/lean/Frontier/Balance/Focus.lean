import Frontier.Balance.Near
import Frontier.Reserve.Supply
import Frontier.Forcing.Gaps

/-! Hit one prescribed small decrement in logarithmic coordinates. -/
namespace Frontier.Balance
open Finset
open scoped Classical
noncomputable section
open Reserve Forcing Real
variable {J : Type} [Fintype J] {C : Chart J} {R : ℕ → Prop} {k N : ℕ}
variable {X S T η a : ℝ} {r : J → ℝ}

theorem precision {η a : ℝ} {q : ℕ} (he : 0 < η) (hb : η ≤ 1/4) (ha : 0 < a) (hu : a ≤ η)
    (hl : 1/a + 1 < q) (hh : (q:ℝ) ≤ (1+η)*(1/a+1)) :
    a - 3*η*a ≤ w q ∧ w q ≤ a := by
  have hp : (1:ℝ) < q := by linarith [one_div_pos.mpr ha]
  have hq : 1 < q := by exact_mod_cast hp
  have ht := price hq
  have hd : (q:ℝ)*a ≤ 1+3*η := by
    have hg : (1/a+1)*a = 1+a := by field_simp
    calc
      _ ≤ (1+η)*(1/a+1)*a := mul_le_mul_of_nonneg_right hh ha.le
      _ = (1+η)*(1+a) := by rw [mul_assoc,hg]
      _ ≤ 1+3*η := by nlinarith
  constructor
  · apply le_trans _ ht.1
    rw [le_div_iff₀ (by linarith : 0 < (q:ℝ))]
    linarith [mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ 1-3*η),sq_nonneg η]
  apply le_trans ht.2
  rw [div_le_iff₀ (by linarith : 0 < (q:ℝ)-1)]
  have he' : 1/a < (q:ℝ)-1 := by linarith
  rw [div_lt_iff₀ ha] at he'
  linarith

def factor (J : Type) [Fintype J] : ℝ := Fintype.card J+1

structure Room (C : Chart J) (R : ℕ → Prop) (k : ℕ) (η X : ℝ) : Prop where
  pos : 0 < η
  small : η ≤ 1/4
  tune : 3*η*C.M ≤ C.ε*(C.μ*C.μ)
  base : 4 ≤ X
  big : (k:ℝ)*C.M ≤ X
  cheap : C.M ≤ η*X
  reserve : Supply R η C.M (2*factor J) X

theorem room (C : Chart J) (hr : Bands R) (k : ℕ) : ∃ η X, Room C R k η X := by
  have hm : 0 < C.M := by linarith [C.base]
  let η := min (1/4) (C.ε*(C.μ*C.μ)/(3*C.M))
  have he : 0 < η := lt_min (by norm_num)
    (div_pos (mul_pos C.small (mul_pos C.ratio.pos C.ratio.pos)) (by positivity))
  obtain ⟨A,_,ha⟩ := supply hr he hm (2*factor J)
  let X := max A (max 4 (max (k*C.M) (C.M/η)))
  have ht : η ≤ C.ε*(C.μ*C.μ)/(3*C.M) := min_le_right _ _
  rw [le_div_iff₀ (by positivity : 0 < 3*C.M)] at ht
  have hv : X ≥ max 4 (max (k*C.M) (C.M/η)) := le_max_right _ _
  obtain ⟨hb,hk⟩ := max_le_iff.mp hv
  obtain ⟨hg,hc⟩ := max_le_iff.mp hk
  rw [div_le_iff₀ he] at hc
  exact ⟨η,X,he,min_le_left _ _,by linarith,hb,hg,by linarith,
    fun x hx => ha x ((le_max_left _ _).trans hx)⟩

theorem Room.limit (h : Room C R k η X) (hs : 0 < S) (hx : X ≤ 1/S) : C.M*S ≤ η := by
  rw [le_div_iff₀ hs] at hx
  linarith [mul_le_mul_of_nonneg_right h.cheap hs.le,mul_le_mul_of_nonneg_left hx h.pos.le]

end
end Frontier.Balance
