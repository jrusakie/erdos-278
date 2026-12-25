import Frontier.Bags.Cycle

/-! Exact penalty missed by matching the two paths by meetings alone. -/
namespace Frontier.Bags.Cycle
open Finset Six Peel
open scoped Classical
noncomputable section

theorem inevitable_pair : inevitable n 92378 := by
  intro b
  by_cases h : b 0 % 2 = b 1 % 2
  · exact ⟨0,1,by decide,h,by decide⟩
  by_cases k : b 1 % 2 = b 2 % 2
  · exact ⟨1,2,by decide,k,by decide⟩
  by_cases t : b 2 % 2 = b 3 % 2
  · exact ⟨2,3,by decide,t,by decide⟩
  by_cases v : b 3 % 2 = b 4 % 2
  · exact ⟨3,4,by decide,v,by decide⟩
  have hh : b 4 % 2 = b 0 % 2 := by omega
  exact ⟨4,0,by decide,hh,by decide⟩

theorem compared :
    fraction n x short = ∑ i ∈ short, 1/(n i:ℝ) ∧
    fraction n y long = ∑ i ∈ long, 1/(n i:ℝ) ∧
    Best n (Six.cap n 92378) ∧ fraction n x univ = Six.cap n 92378 ∧
    fraction n x short + fraction n y long - fraction n x boundary =
      fraction n x univ + 1/92378 := by
  have hs := (bound_clear positive _ _).2.mpr clear_left
  have hl := (bound_clear positive _ _).2.mpr clear_right
  have ht : Clear n boundary x := by unfold Clear Meets Nat.ModEq; decide
  have hb := (bound_clear positive _ _).2.mpr ht
  have hu : Only n x 3 4 := by unfold Only Meets Nat.ModEq; decide
  have he := (paid positive inevitable_pair x).2.mpr ⟨3,4,by decide,by decide,hu⟩
  refine ⟨hs,hl,⟨⟨_,he.symm⟩,?_⟩,he,?_⟩
  · rintro _ ⟨a,rfl⟩
    exact (paid positive inevitable_pair a).1
  have hh : (∑ i ∈ short ∪ long, 1/(n i:ℝ)) + (∑ i ∈ short ∩ long, 1/(n i:ℝ)) =
      (∑ i ∈ short, 1/(n i:ℝ)) + (∑ i ∈ long, 1/(n i:ℝ)) := sum_union_inter
  rw [same.1,show short ∪ long = univ by decide] at hh
  rw [hs,hl,hb,he,Six.cap]
  linarith only [hh]

end
end Frontier.Bags.Cycle
