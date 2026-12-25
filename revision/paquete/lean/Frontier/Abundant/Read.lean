import Frontier.Abundant.Letters

/-! If the graph only shrinks, every user must keep meeting
the same short row in any coordinate it uses. -/
namespace Frontier.Abundant
open Finset Orbit Anchor
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
variable {H : Finset I} {D : Finset ℕ} {M : ℕ}
theorem directed (hp : Private n s d) (hn : Compact.Nested n s b a)
    (hi : i ∈ s) (hj : j ∈ s) (hu : q ∣ Anchor.low n d i)
    (he : Anchor.low n d j = q) (hb : b i ≡ b j [MOD q]) :
    a i ≡ a j [MOD q] := by
  by_cases hh : i = j
  · rw [hh]
  have hl := common hp hi hj hh
  have hm : (n i).gcd (n j) ∣ q :=
    he ▸ (show (n i).gcd (n j) ∣ Anchor.low n d j from
      Nat.dvd_gcd (Nat.gcd_dvd_right _ _) hl)
  have ht : q ∣ (n i).gcd (n j) := Nat.dvd_gcd (hu.trans (Nat.gcd_dvd_left _ _))
    (he ▸ Nat.gcd_dvd_left _ _)
  exact (hn i hi j hj (hb.of_dvd hm)).of_dvd ht

theorem shrink (hp : Private n s d) (ha : Full n (s \ H) d D a)
    (hn : Compact.Nested n s b a) : Full n (s \ H) d D b := by
  refine ⟨ha.size,?_⟩
  intro q hq i hi j hj he
  obtain ⟨hu,hu'⟩ := mem_filter.mp (show i ∈ group n (s \ H) d q from hi)
  obtain ⟨hv,hv'⟩ := mem_filter.mp (show j ∈ group n (s \ H) d q from hj)
  exact ha.rigid q hq hi hj (directed hp hn (sdiff_subset hu) (sdiff_subset hv)
    (dvd_of_eq hu'.symm) hv' he)

theorem read_back (hp : Private n s d) (h : Shape n s d D H) (ha : Full n (s \ H) d D a)
    (hn : Compact.Nested n s b a) (hq : q ∈ D)
    (hi : i ∈ s) (hj : j ∈ s) (hu : q ∣ Anchor.low n d i) (hv : q ∣ Anchor.low n d j)
    (hm : a i ≡ a j [MOD q]) : b i ≡ b j [MOD q] := by
  have hb := shrink hp ha hn
  obtain ⟨k,hk,hk',hk''⟩ := hb.read hq (h.base.1 _ hq) (b i)
  obtain ⟨l,hl,hl',hl''⟩ := hb.read hq (h.base.1 _ hq) (b j)
  have hk₁ := directed hp hn hi (sdiff_subset hk) hu hk' hk''
  have hl₁ := directed hp hn hj (sdiff_subset hl) hv hl' hl''
  have ek : k = l := ha.rigid _ hq (mem_filter.mpr ⟨hk,hk'⟩) (mem_filter.mpr ⟨hl,hl'⟩)
    (hk₁.symm.trans (hm.trans hl₁))
  exact hk''.trans (ek.symm ▸ hl''.symm)

end
end Frontier.Abundant
