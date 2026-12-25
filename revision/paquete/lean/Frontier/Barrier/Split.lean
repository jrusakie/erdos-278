import Frontier.Barrier.Log

namespace Frontier.Barrier
open Finset
noncomputable section

def skew (R : ℕ) (s a : Finset ℕ) := (score R a:ℝ) - score R (s \ a)
def logGap (R : ℕ) (s a : Finset ℕ) :=
  (∑ p ∈ a, step R p) - ∑ p ∈ s \ a, step R p

variable {m R h q : ℕ} {s a b : Finset ℕ}

theorem flip (ha : a ⊆ s) (R : ℕ) :
    skew R s (s \ a) = -skew R s a ∧ logGap R s (s \ a) = -logGap R s a := by
  simp only [neg_sub,skew,logGap,Finset.sdiff_sdiff_eq_self ha,and_self]

theorem spaced (hc : Cluster m R s) (ha : a ⊆ s) (hb : b ⊆ s) (he : a ≠ b) :
    2 * (gap m:ℝ) ≤ |skew R s a - skew R s b| := by
  have hh (t : Finset ℕ) (ht : t ⊆ s) :
      (score R (s \ t):ℝ) + score R t = score R s := by
    exact_mod_cast (show score R (s \ t) + score R t = score R s from sum_sdiff ht)
  rw [skew,skew,le_abs]
  rcases hc.spaced a ha b hb he with h|h
  · have hg : (gap m:ℝ)+score R a ≤ score R b := by exact_mod_cast h
    right
    linarith only [hh a ha,hh b hb,hg]
  · have hg : (gap m:ℝ)+score R b ≤ score R a := by exact_mod_cast h
    left
    linarith only [hh a ha,hh b hb,hg]

theorem cumulative (hc : Cluster m R s) (ha : a ⊆ s) :
    |logGap R s a - skew R s a| ≤ 2*m := by
  have he (t : Finset ℕ) (ht : t ⊆ s) :
      |(∑ p ∈ t, step R p) - (score R t:ℝ)| ≤ 2*(t.card:ℝ) := by
    rw [score,Nat.cast_sum, ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ t).trans
    apply (sum_le_sum (g := fun _ => (2:ℝ))
      (fun p hp => small_error hc (ht hp))).trans
    simp [mul_comm]
  have h₀ : ((s \ a).card:ℝ)+a.card = m := by
    exact_mod_cast (card_sdiff_add_card_eq_card ha).trans hc.size
  rw [logGap,skew,abs_le]
  obtain ⟨hl,hu⟩ := abs_le.mp (he a ha)
  obtain ⟨hv,hw⟩ := abs_le.mp (he _ sdiff_subset)
  constructor <;> linarith only [h₀,hl,hu,hv,hw]

theorem upper (hc : Cluster m R s) (ha : a ⊆ s) :
    score R a ≤ m * R := by
  have hh : ∀ p ∈ a, weight R p ≤ R := by
    intro p hp
    have := (hc.short p (ha hp)).2.1
    unfold weight
    omega
  calc
    _ ≤ a.card * R := by simpa only [score,sum_const,smul_eq_mul] using sum_le_sum hh
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card ha).trans_eq hc.size)

theorem orient (hc : Cluster m R s) (hs : s.Nonempty) (ha : a ⊆ s) :
    ∃ b ⊆ s, (b = a ∨ b = s \ a) ∧ ∃ h : ℕ, 0 < h ∧ h ≤ m*R ∧ skew R s b = h := by
  have hne : a ≠ s \ a := by
    obtain ⟨p,hp⟩ := hs
    intro he
    have hi : p ∈ a ↔ p ∈ s \ a := he ▸ Iff.rfl
    simp [hp] at hi
  have aux (b : Finset ℕ) (h₁ : b ⊆ s)
      (h₃ : gap m + score R (s \ b) ≤ score R b) :
      ∃ h : ℕ, 0 < h ∧ h ≤ m*R ∧ skew R s b = h := by
    have hh := upper hc h₁
    have := slack_large m
    unfold gap at h₃
    refine ⟨score R b - score R (s \ b),by omega,by omega,?_⟩
    rw [Nat.cast_sub (by omega : score R (s \ b) ≤ score R b)]
    rfl
  rcases hc.spaced a ha (s \ a) sdiff_subset hne with h|h
  · refine ⟨s \ a,sdiff_subset,Or.inr rfl,aux _ sdiff_subset ?_⟩
    rwa [Finset.sdiff_sdiff_eq_self ha]
  · exact ⟨a,ha,Or.inl rfl,aux a ha h⟩

theorem strict (hc : Cluster m R s) (ha : a ⊆ s) (hb : b ⊆ s)
    (ht : Target m R h q s) (hle : h ≤ m*R) (he : skew R s a = h)
    (hne : a ≠ b) : |logGap R s a - step R q| < |logGap R s b - step R q| := by
  have hs := spaced hc ha hb hne
  rw [gap] at hs
  push_cast at hs
  have h₀ := abs_le.mp (target_error ht hle)
  have h₁ := abs_le.mp (cumulative hc ha)
  have h₂ := abs_le.mp (cumulative hc hb)
  have hm := Nat.cast_nonneg (α := ℝ) m
  have hL : (m:ℝ)+1 ≤ slack m := by exact_mod_cast slack_large m
  have hu : |logGap R s a - step R q| ≤ 2*m+2*(slack m:ℝ) := by
    rw [abs_le]
    constructor <;> linarith only [h₀.1,h₀.2,h₁.1,h₁.2,he]
  apply lt_of_le_of_lt hu
  rw [lt_abs]
  rcases le_abs.mp hs with hh|hh
  · right
    linarith only [hm,hL,hh,h₂.1,h₂.2,he,h₀.1,h₀.2]
  · left
    linarith only [hm,hL,hh,h₂.1,h₂.2,he,h₀.1,h₀.2]

end
end Frontier.Barrier
