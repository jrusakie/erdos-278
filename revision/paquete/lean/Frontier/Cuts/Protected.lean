import Frontier.Cuts.Third

/-! Bound the loss of pair charges discarded due to a third row. -/
namespace Frontier.Cuts
open Finset Six Compact Peel
open scoped Classical
noncomputable section

variable {r N B : ℕ} {F : Fin r → Fin r → Prop} {n a b : Fin r → ℕ}
variable {i j k : Fin r} {e : Fin r × Fin r}

def rest (e : Fin r × Fin r) := (univ : Finset (Fin r)) \ {e.1,e.2}

theorem collective (n b : Fin r → ℕ) (e : Fin r × Fin r) :
    (joint n b e).card ≤ (solo n b e).card + ∑ k ∈ rest e, (crowd n b e k).card := by
  have hh : joint n b e ⊆ solo n b e ∪ (rest e).biUnion (crowd n b e) := by
    intro x hx
    by_cases hc : (rows n b x).card ≤ 2
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hc⟩)
    have ht : ¬ rows n b x ⊆ {e.1,e.2} := by
      intro ht
      apply hc
      refine (card_le_card ht).trans ?_
      exact (card_insert_le _ _).trans (by simp)
    obtain ⟨k,hk,hv⟩ := not_subset.mp ht
    have hu : k ∈ rest e := mem_sdiff.mpr ⟨mem_univ _,hv⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨k,hu,mem_inter.mpr ⟨hx,
      mem_filter.mpr ⟨(mem_filter.mp hx).1,mem_rows.mp hk⟩⟩⟩)
  exact (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))

theorem Model.discard (h : Model F n N B) (he : e ∈ pending F a) :
    share n (joint n (paint a) e) ≤ share n (solo n (paint a) e) + (r:ℝ)*(4/(N:ℝ)^3) := by
  have hc : (rest e).card ≤ r := by
    simpa using card_le_univ (rest e)
  have he' : (∑ k ∈ rest e, share n (crowd n (paint a) e k)) ≤ (r:ℝ)*(4/(N:ℝ)^3) := by
    calc
      _ ≤ ∑ _k ∈ rest e, (4:ℝ)/(N:ℝ)^3 := by
        apply sum_le_sum
        intro k hk
        obtain ⟨h₁,h₂⟩ := not_or.mp (show ¬(k=e.1 ∨ k=e.2) by
          simpa using (mem_sdiff.mp hk).2)
        exact h.third he h₁ h₂
      _ = ((rest e).card:ℝ)*(4/(N:ℝ)^3) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)
  refine le_trans ?_ (add_le_add (le_refl _) he')
  simp only [share,div_eq_mul_inv,← sum_mul,← add_mul,← Nat.cast_sum]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast collective n (paint a) e

end
end Frontier.Cuts
