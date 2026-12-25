import Frontier.Balance.Focus

/-! Each row of the next batch has its own interval. -/
namespace Frontier.Balance
open Finset
open scoped Classical
noncomputable section
open Reserve Forcing Real
variable {J : Type} [Fintype J] {C : Chart J} {R : ℕ → Prop} {k N : ℕ}
variable {X S T η a : ℝ} {r : J → ℝ}

def Hit (C : Chart J) (T : ℝ) (r : J → ℝ) (i : J) (q : ℕ) :=
  4*C.c i*T ≤ r i - w q ∧ r i - w q ≤ (4*C.c i+C.ε)*T

def Next (C : Chart J) (S T : ℝ) := T = C.μ*S ∨ T = C.μ*(C.μ*S)

theorem Next.bounds (h : Next C S T) (hs : 0 < S) :
    0 < T ∧ C.μ*(C.μ*S) ≤ T ∧ T ≤ C.μ*S ∧ T ≤ S/2 := by
  have ha := mul_pos C.ratio.pos hs
  have hb := mul_pos C.ratio.pos ha
  have he := mul_le_mul_of_nonneg_right C.ratio.bound hs.le
  have hg := mul_le_mul_of_nonneg_right C.ratio.bound ha.le
  rcases h with rfl|rfl <;> refine ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem Room.row (h : Room C R k η X) (hs : 0 < S) (hx : X ≤ 1/S)
    (ht : Next C S T) (hr : Shape C S r) (hn : 0 < N)
    (hb : log N ≤ 2*factor J*(log (1/S))^2) (i : J) :
    ∃ q : ℕ, Clean R N q ∧ k < q ∧ (q:ℝ) ≤ 1/S ∧ Hit C T r i q := by
  obtain ⟨h₁,h₂,_,h₃⟩ := ht.bounds hs
  let a := r i - 4*C.c i*T
  have hc : (1:ℝ) ≤ C.c i := by exact_mod_cast C.positive i
  have hl : 2*S ≤ a := by
    unfold a
    linarith [(hr i).1,mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (C.c i:ℝ)),
      mul_le_mul_of_nonneg_right hc hs.le]
  have hp : 0 < a := by linarith
  have hu : a ≤ C.M*S := sub_le_self _ (by positivity) |>.trans (hr.bound hs i)
  have he : a ≤ η := hu.trans (h.limit hs hx)
  have hm : 0 < C.M := by linarith [C.base]
  have hv : 1/S ≤ C.M*(1/a) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hs hp]
    linarith
  obtain ⟨q,hq,hq',hq''⟩ := h.reserve _ hx N hn hb (1/a+1) (by linarith)
  have hg : (k : ℝ) < q := by
    apply lt_of_mul_lt_mul_left _ hm.le
    linarith [h.big,mul_lt_mul_of_pos_left hq' hm]
  have hd : 1/a ≤ 1/S/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),div_mul_eq_mul_div,div_le_div_iff₀ hp hs]
    linarith
  have hf : (q:ℝ) ≤ 1/S := by
    have hh := mul_le_mul_of_nonneg_right h.small (by positivity : 0 ≤ 1/a+1)
    linarith [h.base]
  obtain ⟨ha,hb'⟩ := precision h.pos h.small hp he hq' hq''
  have hy : 3*η*a ≤ C.ε*T := by
    linarith [mul_le_mul_of_nonneg_left hu h.pos.le,mul_le_mul_of_nonneg_right h.tune hs.le,
      mul_le_mul_of_nonneg_left h₂ C.small.le]
  refine ⟨q,hq,by exact_mod_cast hg,hf,?_⟩
  unfold Hit
  unfold a at ha hb' hy
  constructor <;> linarith

end
end Frontier.Balance
