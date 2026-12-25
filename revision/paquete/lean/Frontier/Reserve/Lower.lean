import Frontier.Reserve.Color

/-! A logarithmic mass lower bound away from an arbitrary small
collection of forbidden divisors. -/
namespace Frontier.Reserve
open Finset Real
open scoped Classical
noncomputable section
open Chebyshev Forcing

def mass (s : Finset ℕ) := ∑ p ∈ s, log (p:ℝ)
def upto (x : ℝ) := (Ioc 0 ⌊x⌋₊).filter Nat.Prime

theorem mem_upto {p : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    p ∈ upto x ↔ p.Prime ∧ (p:ℝ) ≤ x := by
  simp only [upto,mem_filter,mem_Ioc,Nat.le_floor_iff hx]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.pos,h.2⟩,h.1⟩⟩

theorem gain {x y : ℝ} (h : x ≤ y) :
    mass (upto y \ upto x) = θ y - θ x := by
  have hh : upto x ⊆ upto y := filter_subset_filter _ (Ioc_subset_Ioc le_rfl (Nat.floor_mono h))
  exact eq_sub_of_add_eq (sum_sdiff hh)

theorem mass_mono {s t : Finset ℕ} (h : s ⊆ t) : mass s ≤ mass t := by
  apply sum_le_sum_of_subset_of_nonneg h
  intro i _ _
  rcases i.eq_zero_or_pos with rfl|hp
  · simp
  exact log_nonneg (by exact_mod_cast hp)

theorem removed (N : ℕ) (hn : 0 < N) : mass N.primeFactors ≤ log N := by
  have hp (p : ℕ) (h : p ∈ N.primeFactors) : 0 < (p:ℝ) :=
    Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors h).pos
  have hh := Nat.le_of_dvd hn N.prod_primeFactors_dvd
  rw [mass,← Real.log_prod (fun p h => (hp p h).ne')]
  have hu := Nat.cast_le (α := ℝ) |>.mpr hh
  rw [Nat.cast_prod] at hu
  exact log_le_log (prod_pos hp) hu

theorem broad : ∃ X : ℝ, 1 ≤ X ∧
    ∀ x ≥ X, 3*slope*x ≤ θ (8*x) - θ x := by
  obtain ⟨D,hD⟩ := upper_psi
  obtain ⟨X,hX,hF⟩ := fit_large
  obtain ⟨c,hc⟩ := psi_sub_theta_le_mul_sqrt
  let δ := slope/4
  have hδ : 0 < δ := div_pos slope_pos (by norm_num)
  refine ⟨max X (max (D/δ) ((c/δ)^2)),le_trans (by linarith : 1 ≤ X) (le_max_left _ _),?_⟩
  intro x hx
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hx
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  rw [div_le_iff₀ hδ] at h₃
  have hx' : 0 < x := by linarith
  have he : c ≤ Real.sqrt (8*x) * δ := by
    rw [← div_le_iff₀ hδ]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have ht := mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg (8*x))
  rw [mul_right_comm,Real.mul_self_sqrt (by linarith : 0 ≤ 8*x)] at ht
  have ha := (hF (8*x) (by linarith)).1
  unfold δ at h₃ ht
  linarith [hc (8*x),F_le (8*x),theta_le_psi x,hD x hx'.le,mul_pos slope_pos hx']

def Fresh (R : ℕ → Prop) (N : ℕ) (p : ℕ) :=
  p.Prime ∧ ¬R p ∧ p.Coprime N

theorem supplies {R : ℕ → Prop} (hr : Bands R) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x ≥ X, ∀ N : ℕ, 0 < N → log N ≤ slope*x →
      ∃ s : Finset ℕ, slope*x < mass s ∧
        ∀ p ∈ s, Fresh R N p ∧ x < p ∧ (p:ℝ) ≤ 512*x := by
  obtain ⟨X,hX,h⟩ := broad
  refine ⟨X,hX,?_⟩
  intro x hx N hn hb
  obtain ⟨t,ht,hu,hl⟩ := hr x (hX.trans hx)
  have hp : 0 < t := by linarith
  let v := upto (8*t) \ upto t
  refine ⟨v \ N.primeFactors,?_,?_⟩
  · have hh : 3*slope*t ≤ mass v := by unfold v; rw [gain (by linarith : t ≤ 8*t)]; exact h t (hx.trans ht)
    have he : mass v ≤ mass (v \ N.primeFactors) + mass N.primeFactors :=
      by
        have h₁ : v ⊆ (v \ N.primeFactors) ∪ N.primeFactors := by
          intro p he
          by_cases hq : p ∈ N.primeFactors
          · exact mem_union_right _ hq
          exact mem_union_left _ (mem_sdiff.mpr ⟨he,hq⟩)
        apply (mass_mono h₁).trans
        unfold mass
        rw [sum_union sdiff_disjoint]
    linarith [removed N hn,mul_le_mul_of_nonneg_left ht slope_pos.le,
      mul_pos slope_pos (show 0 < x by linarith)]
  intro p hmem
  obtain ⟨ha,hb'⟩ := mem_sdiff.mp hmem
  obtain ⟨hy,hz⟩ := mem_sdiff.mp ha
  obtain ⟨hq,hp'⟩ := (mem_upto (by linarith : 0 ≤ 8*t)).mp hy
  have hg : t < p := lt_of_not_ge (fun hh => hz ((mem_upto hp.le).mpr ⟨hq,hh⟩))
  exact ⟨⟨hq,hl p hg hp',hq.coprime_iff_not_dvd.mpr fun hd =>
    hb' (Nat.mem_primeFactors.mpr ⟨hq,hd,hn.ne'⟩)⟩,ht.trans_lt hg,by linarith⟩

end
end Frontier.Reserve
