import Frontier.Orbit.Partition

/-! Exact number of profiles needed for a menu, up to arbitrary
reoptimization in exterior families. -/
namespace Frontier.Orbit
open Finset Relabel Menu
open scoped Classical
noncomputable section
variable {I : Type*} {n a b : I → ℕ} {s : Finset I} {d : ℕ}

def number (n : I → ℕ) (s : Finset I) (d : ℕ) :=
  ∏ p ∈ d.primeFactors, (palette n s d p).card

theorem canonical (h : Private n s d) {S : Finset Vector}
    (hs : Basis d (universeOf n s d) S) : S.card = number n s d := by
  have ha (v : ↥S) : ∃ a : I → ℕ, profile n s d a = v.val := hs.1 v.property
  choose a he using ha
  let f (v : ↥S) := pattern h (a v)
  have hin : Function.Injective f := by
    intro v w hv
    have hh := (match_iff h).mpr ((pattern_iff h).mp hv)
    rw [he,he] at hh
    exact Subtype.ext (unique h.dpos hs.2.2 v.property w.property hh
      ((rigidity h.dpos).mp ⟨PriceLe.refl rfl,PriceLe.refl rfl⟩))
  have hon : Function.Surjective f := by
    intro z
    obtain ⟨x,rfl⟩ := surjective h z
    obtain ⟨y,hy,hh⟩ := (inevitable h x hs.1).mp (hs.2.1 _ ⟨x,rfl⟩)
    let w : ↥S := ⟨_,hy⟩
    have hew : profile n s d (a w) = profile n s d y := he w
    have hv := (match_iff h).mpr hh
    rw [← hew] at hv
    exact ⟨w,((pattern_iff h).mpr ((match_iff h).mp hv)).symm⟩
  have hc : Fintype.card (Pattern n s d) = number n s d := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_coe]
    exact prod_coe_sort (s := d.primeFactors) (f := fun p => (palette n s d p).card)
  rw [← hc,← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.ofBijective f ⟨hin,hon⟩)

theorem exact (h : Private n s d) :
    ∃ S : Finset Vector, Basis d (universeOf n s d) S ∧ S.card = number n s d ∧
      ∀ U : Finset Vector, (↑U : Set Vector) ⊆ universeOf n s d →
        (∀ a, DistinctTailLe (spanOf n s) d (↑U) (profile n s d a)) → number n s d ≤ U.card := by
  have ht := Plan.ofList_valid s.toList s.nodup_toList
  have hh : d ∣ spanOf n (Plan.ofList s.toList).rows := by
    rw [Plan.ofList_rows,toList_toFinset]
    exact h.divides
  obtain ⟨S,_,hs⟩ := exists_basis h.pos ht hh
  rw [Plan.ofList_rows,toList_toFinset] at hs
  have he := canonical h hs
  refine ⟨S,hs,he,?_⟩
  intro U hu hi
  rw [← he]
  apply (property h.pos h.divides hs).2.1 U hu
  rintro _ ⟨a,rfl⟩
  exact (Packing.arbitrary (span_pos h.pos _) h.divides).mp (hi a)

end
end Frontier.Orbit
