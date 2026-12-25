import Frontier.Packing.Batch

/-! If the residual density is still at least twice the tolerance,
an extension spends a positive amount while preserving the invariant. -/
namespace Frontier.Packing
open Finset
open scoped Classical
noncomputable section
variable {P k D : ℕ} {a : Vector} {s : Finset ℕ} {ε : ℝ}

def live (D : ℕ) (s : Finset ℕ) (a : Vector) :=
  (range D).filter (avoids id s a)

theorem number (D : ℕ) (s : Finset ℕ) (a : Vector) :
    (live D s a).card = holes D s a := by
  rw [live,card_filter]; rfl

theorem support (h : Good P k D s) (a : Vector) : onCells D (live D s a) s a := by
  intro x hx
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ h.pos),?_⟩
  intro i hi
  rw [Nat.mod_mod_of_dvd _ (show id i ∣ D from h.legal i hi)]
  exact hx _ hi

theorem stage (hp : 0 < P) (h : Good P k D s) (he : 0 < ε) (hl : ε < 1)
    (hu : 2*ε ≤ density D s a) (hin : density D s a + (1-ε)*rate s ≤ 1) :
    ∃ (q : ℕ) (w : Finset ℕ) (c : Vector), Good P k q w ∧ rate w ≤ 1 ∧
      density q w c + (1-ε)*rate w ≤ 1 ∧ rate s + ε*ε/2 ≤ rate w := by
  have hd : (0:ℝ) < D := by exact_mod_cast h.pos
  have hn : (live D s a).Nonempty := by
    rw [← card_pos,number]
    by_contra! hz
    have hh := Nat.eq_zero_of_le_zero hz
    rw [density,hh,Nat.cast_zero,zero_div] at hu
    linarith
  obtain ⟨t,ht,hr,hr'⟩ := window (k+D+P) (show 0 < ε*ε*D/2 by positivity)
  have hc (z : ℕ) (hz : z ∈ t) : z.Prime ∧ k < z ∧ D.Coprime z ∧ P.Coprime z := by
    obtain ⟨hz',hz''⟩ := ht z hz
    exact ⟨hz',by omega,foreign h.pos hz' (by omega),foreign hp hz' (by omega)⟩
  have hb (x : ℕ) (hx : x ∈ live D s a) : x < D := mem_range.mp (mem_filter.mp hx).1
  obtain ⟨w,c,hw,_,hw',hcost⟩ := batch h (support h a) hb hn hc
  let q := D * ∏ p ∈ t, p
  have hr₀ : ε*ε/2 ≤ rate t / D := (le_div_iff₀ hd).mpr (by linarith)
  have hr₁ : rate t / D ≤ ε*ε := (div_le_iff₀ hd).mpr (by linarith)
  have hpos : 0 < rate t / D := (show 0 < ε*ε/2 by positivity).trans_le hr₀
  have hfinal : density q w c * (density D s a + rate t / D) ≤
      density D s a * density D s a := by
    have hval : density D s a = (live D s a).card / (D:ℝ) := by rw [number]; rfl
    conv_lhs => rw [hval,← add_div,← mul_div_assoc]
    rw [show density D s a * density D s a =
        density D s a * ↑(live D s a).card / (D:ℝ) by rw [mul_div_assoc,← hval]]
    exact div_le_div_of_nonneg_right hcost hd.le
  obtain ⟨h₁,h₂⟩ := update he hl hu hpos hr₁ hin hfinal
  exact ⟨q,w,c,hw,hw'.symm ▸ h₁,by rw [hw']; exact h₂,
    by rw [hw']; exact add_le_add_right hr₀ _⟩

end
end Frontier.Packing
