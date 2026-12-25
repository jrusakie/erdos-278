import Frontier.Barrier.Sharp

/-! Oriented logarithmic differences for two fibres. Distinct signed
sums and a common product turn strict inequalities into unique optima. -/
namespace Frontier.Forcing
open Finset Real Barrier
open scoped Classical
noncomputable section

abbrev g := logGap 1
abbrev w := step 1

variable {s a b : Finset ℕ} {p q : ℕ}

theorem price (hp : 1 < p) : 1/(p:ℝ) ≤ w p ∧ w p ≤ 1/((p:ℝ)-1) := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  have hv : (0:ℝ) < p := by linarith
  have ht : (0:ℝ) < p-1 := by linarith
  have h := div_pos hv ht
  have h₁ := Real.one_sub_inv_le_log_of_pos h
  have h₂ := Real.log_le_sub_one_of_pos h
  rw [show 1-((p:ℝ)/(p-1:ℝ))⁻¹ = 1/(p:ℝ) by field_simp; ring] at h₁
  rw [show (p:ℝ)/(p-1:ℝ)-1 = 1/(p-1:ℝ) by field_simp; ring] at h₂
  simpa only [w,step,Nat.cast_one,one_pow,one_mul] using And.intro h₁ h₂

theorem g_eq (hi : Independent s) (ha : a ⊆ s) :
    g s a = log (part s (s \ a):ℝ) - log (part s a:ℝ) := by
  simpa only [Nat.cast_one,one_pow,one_mul] using (ratio hi ha 1).symm

theorem unique (hi : Independent s) (ha : a ⊆ s) (hb : b ⊆ s)
    (he : g s a = g s b) : a = b := by
  have hh : (part s a:ℝ)*part s (s \ a) = (part s b:ℝ)*part s (s \ b) := by
    exact_mod_cast (product s a).trans (product s b).symm
  have hl := congrArg log hh
  rw [log_mul (part_pos hi a).ne' (part_pos hi _).ne',
    log_mul (part_pos hi b).ne' (part_pos hi _).ne'] at hl
  rw [g_eq hi ha,g_eq hi hb] at he
  apply identify hi ha hb
  have ht : log (part s a:ℝ) = log (part s b:ℝ) := by linarith
  exact_mod_cast Real.log_injOn_pos (part_pos hi a) (part_pos hi b) ht

theorem nonzero (hi : Independent s) (hs : s.Nonempty) (ha : a ⊆ s) : g s a ≠ 0 := by
  intro he
  have hf : g s (s \ a) = -g s a := (flip ha 1).2
  have hu := unique hi ha sdiff_subset (by rw [hf,he,neg_zero])
  obtain ⟨p,hp⟩ := hs
  have hh : p ∈ a ↔ p ∉ a := by
    conv_lhs => rw [hu]
    simp only [mem_sdiff,hp,true_and]
  exact (iff_not_self hh)

theorem better (hi : Independent s) (ha : a ⊆ s) (hb : b ⊆ s)
    (hl : |g s a| < |g s b|) : total s a < total s b := by
  rw [g_eq hi ha,g_eq hi hb,abs_sub_comm,
    abs_sub_comm (log (part s (s \ b):ℝ))] at hl
  have he : part s a * part s (s \ a) = part s b * part s (s \ b) :=
    (product _ _).trans (product _ _).symm
  have hr := Barrier.compare (part_pos hi a) (part_pos hi (s \ a))
    (part_pos hi b) (part_pos hi (s \ b)) (by exact_mod_cast he) hl
  unfold total
  exact_mod_cast hr

def rivals (s a : Finset ℕ) := s.powerset.filter fun b => 0 < g s b ∧ g s b < g s a

theorem rival {s a b : Finset ℕ} :
    b ∈ rivals s a ↔ b ⊆ s ∧ 0 < g s b ∧ g s b < g s a := by
  rw [rivals,mem_filter,mem_powerset]

theorem if_first (hi : Independent s) (hs : s.Nonempty) (ha : a ⊆ s)
    (hpos : 0 < g s a) (h : rivals s a = ∅) (hb : b ⊆ s)
    (hne : a ≠ b) (hne' : a ≠ s \ b) : total s a < total s b := by
  have aux (c : Finset ℕ) (hc : c ⊆ s) (h₁ : 0 < g s c) (h₂ : a ≠ c) :
      g s a < g s c := by
    rcases lt_trichotomy (g s a) (g s c) with hl|hl|hl
    · exact hl
    · exact (h₂ (unique hi ha hc hl)).elim
    · have h' := (rival (a := a)).mpr ⟨hc,h₁,hl⟩
      rw [h] at h'
      contradiction
  apply better hi ha hb
  rw [abs_of_pos hpos]
  rcases (nonzero hi hs hb).lt_or_gt with hl|hl
  · rw [abs_of_neg hl,← (flip hb 1).2]
    exact aux _ sdiff_subset (by rw [show g s (s \ b) = -g s b from (flip hb 1).2]; linarith) hne'
  · rw [abs_of_pos hl]
    exact aux _ hb hl hne

theorem optimal_iff (hi : Independent s) (hs : s.Nonempty) (ha : a ⊆ s)
    (hpos : 0 < g s a) (h : rivals s a = ∅) (x : ℕ → ℕ) :
    Best s x ↔ cut s x 0 = a ∨ cut s x 1 = a := by
  have hcost (z : ℕ → ℕ) :
      (cut s z 0 = a ∨ cut s z 1 = a) → (clear row s z).card = total s a := by
    rintro (he|he)
    · rw [clear_eq hi hs z (by decide : 0 < 2),he]
    · rw [clear_eq hi hs z (by decide : 1 < 2),he]
  have hother (z : ℕ → ℕ) :
      ¬ (cut s z 0 = a ∨ cut s z 1 = a) → total s a < (clear row s z).card := by
    intro hn
    rw [clear_eq hi hs z (by decide : 0 < 2)]
    apply if_first (b := cut s z 0) hi hs ha hpos h (filter_subset _ _) (fun he => hn (.inl he.symm))
    rw [cut_complement _ _ (by decide : 0 < 2)]
    exact fun he => hn (.inr he.symm)
  constructor
  · intro hx
    by_contra hn
    exact (hx (assignment a)).not_gt ((hcost _ (.inl (first_side ha))).trans_lt (hother x hn))
  · intro he z
    rw [hcost x he]
    by_cases hz : cut s z 0 = a ∨ cut s z 1 = a
    · exact (hcost z hz).ge
    · exact (hother z hz).le

end
end Frontier.Forcing
