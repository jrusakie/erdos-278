import Frontier.Orbit.Width

/-! Any pattern of low residues in a private family can be made
necessary in an optimum, even by genuinely new sets. -/
namespace Frontier.Orbit
open Finset Relabel Menu
open scoped Classical
noncomputable section
variable {I : Type*} {n a b : I → ℕ} {s : Finset I} {d : ℕ}

theorem inevitable (h : Private n s d) (a : I → ℕ) {U : Set Vector}
    (hu : U ⊆ universeOf n s d) :
    PriceLe d U (profile n s d a) ↔
      ∃ b, profile n s d b ∈ U ∧ Same (lowSize n d) s a b := by
  constructor
  · intro hc
    have hh : ∀ u ∈ U, volume d (profile n s d a) ≤ volume d u := by
      intro u hv
      obtain ⟨b,rfl⟩ := hu hv
      rw [fixed h,fixed h]
    obtain ⟨u,hv,he⟩ := prices h.dpos (regular h a) hh hc
    obtain ⟨b,rfl⟩ := hu hv
    exact ⟨b,hv,(match_iff h).mp he⟩
  rintro ⟨b,hb,he⟩
  apply ((rigidity h.dpos).mpr ((match_iff h).mpr he)).1.trans
  rintro _ rfl
  exact PriceLe.refl hb

theorem prescribed {t : Finset ℕ} (h : Private Family.size t d) (a : ℕ → ℕ)
    (k : ℕ) (hk : spanOf Family.size t ≤ k) :
    ∃ r : Finset ℕ, (∀ i ∈ r, k < i) ∧ spanOf id r ∈ r ∧ Disjoint t r ∧
      (spanOf Family.size t).gcd (spanOf id r) = d ∧
      ∀ b, Best (t ∪ r) b → Same (lowSize Family.size d) t a b := by
  have ht := Plan.ofList_valid t.toList t.nodup_toList
  have hh : d ∣ spanOf Family.size (Plan.ofList t.toList).rows := by
    rw [Plan.ofList_rows,toList_toFinset]
    exact h.divides
  obtain ⟨S,_,hs⟩ := exists_basis Family.positive ht hh
  rw [Plan.ofList_rows,toList_toFinset] at hs
  obtain ⟨b,hb,he⟩ := (inevitable h a hs.1).mp (hs.2.1 _ ⟨a,rfl⟩)
  obtain ⟨r,hr,hl,hd,hg,hw⟩ :=
    (physical h.divides hs (show profile Family.size t d a ∈ universeOf Family.size t d from
      ⟨a,rfl⟩) hk).mp ⟨_,hb,(match_iff h).mpr he⟩
  exact ⟨r,hr,hl,hd,hg,fun c hc => (match_iff h).mp (hw c hc)⟩

end
end Frontier.Orbit
