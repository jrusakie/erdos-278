import Frontier.Packing.Stage

/-! Near covers by distinct moduli away from any fixed integer.
In the last version both margins are integral inequalities. -/
namespace Frontier.Packing
open Finset
open scoped Classical
noncomputable section
variable {P k D : ℕ} {a : Vector} {s : Finset ℕ} {ε : ℝ}

theorem iterate (hp : 0 < P) (k : ℕ) (he : 0 < ε) (hl : ε < 1) (j : ℕ) :
    ∃ (q : ℕ) (w : Finset ℕ) (c : Vector), Good P k q w ∧ rate w ≤ 1 ∧
      density q w c + (1-ε)*rate w ≤ 1 ∧
      (density q w c < 2*ε ∨ (j:ℝ)*(ε*ε/2) ≤ rate w) := by
  induction j with
  | zero =>
    exact ⟨1,∅,fun _ => 0,⟨by decide,by simp,by simp,by simp⟩,
      by simp [density,rate,holes,free,avoids]⟩
  | succ j ih =>
    obtain ⟨d,s,a,h,hr,hi,hx⟩ := ih
    rcases lt_or_ge (density d s a) (2*ε) with ht|ht
    · exact ⟨d,s,a,h,hr,hi,.inl ht⟩
    obtain ⟨q,w,c,hw,hw',hu,hv⟩ := stage hp h he hl ht hi
    have hh := hx.resolve_left (not_lt.mpr ht)
    exact ⟨q,w,c,hw,hw',hu,.inr (by push_cast; linarith)⟩

theorem near (hp : 0 < P) (k : ℕ) (he : 0 < ε) (hl : ε < 1) :
    ∃ (q : ℕ) (w : Finset ℕ) (c : Vector), Good P k q w ∧ rate w ≤ 1 ∧
      density q w c < 2*ε := by
  obtain ⟨j,hj⟩ := exists_nat_gt (1/(ε*ε/2))
  obtain ⟨q,w,c,hw,hr,_,h⟩ := iterate hp k he hl j
  have hh := (div_lt_iff₀ (show 0 < ε*ε/2 by positivity)).mp hj
  exact ⟨q,w,c,hw,hr,h.resolve_right (hh.not_ge ∘ fun h' => h'.trans hr)⟩

theorem capacity (h : Good P k D s) (hr : rate s ≤ 1) : ∑ t ∈ s, D/t ≤ D := by
  have he : (↑(∑ t ∈ s, D/t) : ℝ) = (D:ℝ) * rate s := by
    rw [Nat.cast_sum,rate,mul_sum]
    apply sum_congr rfl
    intro i hi
    have hp := Nat.pos_of_dvd_of_pos (h.legal i hi) h.pos
    rw [Nat.cast_div (h.legal i hi) (by exact_mod_cast hp.ne' : (i:ℝ) ≠ 0)]
    ring
  rw [← Nat.cast_le (α := ℝ),he]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) D)

theorem cover (hp : 0 < P) (k H : ℕ) :
    ∃ (q : ℕ) (w : Finset ℕ) (c : Vector), Good P k q w ∧
      (∑ t ∈ w, q/t) ≤ q ∧ H * holes q w c < q := by
  let ε : ℝ := 1/(2*((H:ℝ)+1))
  have he : 0 < ε := by unfold ε; positivity
  have hh : ε < 1 := by
    unfold ε
    rw [div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) H]
  obtain ⟨q,w,c,hw,hr,hu⟩ := near hp k he hh
  refine ⟨q,w,c,hw,capacity hw hr,?_⟩
  have hu' : density q w c < 1/((H:ℝ)+1) := by
    have hu'' : 2*ε = 1/((H:ℝ)+1) := by unfold ε; field_simp
    rwa [← hu'']
  rw [density, div_lt_div_iff₀ (by exact_mod_cast hw.pos : (0:ℝ) < q)
    (by positivity)] at hu'
  rw [← Nat.cast_lt (α := ℝ),Nat.cast_mul]
  nlinarith [Nat.cast_nonneg (α := ℝ) (holes q w c)]

end
end Frontier.Packing
