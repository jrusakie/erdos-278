import Frontier.Forcing.Prescribed
import Frontier.Dyadic.Prices

/-! No deletion except by a common interchange of the two coordinates,
even when the full menu may respond afresh to each distinct extension. -/
namespace Frontier.Forcing
open Finset Barrier
open scoped Classical
noncomputable section

variable {c s a : Finset ℕ} {U : Set Vector} {x y : ℕ → ℕ} {z : ℕ}

theorem extend_side (h : c ⊆ s) (x : ℕ → ℕ) (hz : z < 2) :
    cut s (stitch c x (fun _ => 1-z)) z = cut c x z := by
  ext p
  unfold cut
  rw [mem_filter,mem_filter]
  by_cases hp : p ∈ c
  · simp [stitch,hp,h hp]
  · rw [stitch,ite_eq_right hp]
    simp only [hp,false_and,iff_false]
    omega

theorem restrict_side (h : c ⊆ s) (ha : a ⊆ c) (x y : ℕ → ℕ)
    (he : cut s (stitch c x y) z = a) : cut c x z = a := by
  ext p
  by_cases hp : p ∈ c
  · have hh := Finset.ext_iff.mp he p
    unfold cut at hh ⊢
    rw [mem_filter,stitch,ite_eq_left hp] at hh
    rw [mem_filter]
    simpa only [hp,h hp,true_and] using hh
  · exact iff_of_false (fun h => hp (mem_filter.mp h).1) (fun h => hp (ha h))

theorem glue_cost (h : c ⊆ s) (hg : (spanOf row c).gcd (spanOf row (s \ c)) = 2)
    (x b : ℕ → ℕ) :
    (clear row s (stitch c x b)).card =
      observe row (s \ c) (spanOf row (s \ c)) (fun j => profile row c 2 x (j%2)) b := by
  have hd : Disjoint c (s \ c) := disjoint_left.mpr fun _ hp hh => (mem_sdiff.mp hh).2 hp
  have he := observe_glue pos hd x b
  dsimp only at he
  rw [union_sdiff_of_subset h,hg] at he
  rw [clear_size]
  exact he

theorem must_match (hi : Independent c) (hc : c.Nonempty)
    (realized : ∀ u ∈ U, ∃ y, profile row c 2 y = u)
    (h : DistinctTailLe (spanOf row c) 2 U (profile row c 2 x)) :
    ∃ y, profile row c 2 y ∈ U ∧ (cut c y 0 = cut c x 0 ∨ cut c y 1 = cut c x 0) := by
  let a := cut c x 0
  have ha : a ⊆ c := filter_subset _ _
  obtain ⟨s,d,he,hn,_,hd,hot⟩ := prescribed hi hc ha 1
  obtain ⟨hg,hinj,hfresh⟩ := he.frame hc hn
  have hh : ∃ z < 2, cut c x z = d := by
    rcases hd with hd|hd
    · exact ⟨0,by decide,hd.symm⟩
    · exact ⟨1,by decide,(cut_complement c x (by decide : 0 < 2)).symm.trans hd.symm⟩
  obtain ⟨z,hz,hz'⟩ := hh
  let b := fun _ : ℕ => 1-z
  have hbest : Best s (stitch c x b) := by
    apply (hot _).mpr
    have hh := (extend_side he.incl x hz).trans hz'
    rcases (show z = 0 ∨ z = 1 by omega) with rfl|rfl
    · exact .inl hh
    · exact .inr hh
  obtain ⟨u,hu,b',hb'⟩ := h ℕ row (s \ c) _ (span_pos pos _) hg
    (fun _ h => dvd_lcm h) hinj hfresh b
  obtain ⟨y,rfl⟩ := realized u hu
  rw [← glue_cost he.incl hg,← glue_cost he.incl hg] at hb'
  have hy : Best s (stitch c y b') := fun z => hb'.trans (hbest z)
  have hc' : d ⊆ c := hz' ▸ (show cut c x z ⊆ c from filter_subset _ _)
  have hs : ∃ i < 2, cut c y i = d := by
    rcases (hot _).mp hy with h'|h'
    · exact ⟨0,by decide,restrict_side he.incl hc' _ _ h'⟩
    · exact ⟨1,by decide,restrict_side he.incl hc' _ _ h'⟩
  obtain ⟨i,hi,he⟩ := hs
  have ht : ∃ j < 2, cut c y j = a := by
    rcases hd with hd|hd
    · exact ⟨i,hi,he.trans hd⟩
    · refine ⟨1-i,by omega,?_⟩
      rw [← cut_complement c y hi,he,hd,Finset.sdiff_sdiff_eq_self ha]
  obtain ⟨j,hj,hj'⟩ := ht
  refine ⟨y,hu,?_⟩
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · exact .inl hj'
  · exact .inr hj'

theorem essential (hi : Independent c) (hc : c.Nonempty)
    (realized : ∀ u ∈ U, ∃ y, profile row c 2 y = u) :
    DistinctTailLe (spanOf row c) 2 U (profile row c 2 x) ↔
      ∃ y, profile row c 2 y ∈ U ∧ (cut c y 0 = cut c x 0 ∨ cut c y 1 = cut c x 0) := by
  refine ⟨must_match hi hc realized,?_⟩
  rintro ⟨y,hy,he⟩
  apply TailLe.distinct
  apply PriceLe.tail
  apply two_prices_iff.mpr
  intro a b _
  refine ⟨_,hy,?_⟩
  rcases he with he|he
  · rw [same_cut hi hc he]
  · have hh := congrArg (fun t => c \ t) he
    rw [cut_complement _ _ (by decide : 1 < 2),cut_complement _ _ (by decide : 0 < 2)] at hh
    change cut c y 0 = cut c x 1 at hh
    unfold Dyadic.low Dyadic.high
    rw [cut_cost hi hc y (by decide : 0 < 2),cut_cost hi hc y (by decide : 1 < 2),
      cut_cost hi hc x (by decide : 0 < 2),cut_cost hi hc x (by decide : 1 < 2),he,hh,
      min_comm,max_comm]

end
end Frontier.Forcing
