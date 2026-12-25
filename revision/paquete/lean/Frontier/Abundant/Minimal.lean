import Frontier.Abundant.Read

/-! No placement of the long rows permits deletion of an edge
once all short groups use their full alphabets. -/
namespace Frontier.Abundant
open Finset Orbit Anchor
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
variable {H : Finset I} {D : Finset ℕ} {M : ℕ}
def Minimal (n : I → ℕ) (s : Finset I) (a : I → ℕ) :=
  ∀ b, Compact.Nested n s b a → Compact.Nested n s a b

theorem slot (h : Shape n s d D H) (hi : i ∈ s) (hq : q ∈ D) :
    q ∣ Anchor.low n d i ∨ Nat.Coprime (Anchor.low n d i) q := by
  by_cases hh : i ∈ H
  · left
    rw [h.full _ hh,h.total]
    exact dvd_prod_of_mem _ hq
  by_cases he : Anchor.low n d i = q
  · exact Or.inl (dvd_of_eq he.symm)
  exact Or.inr (h.base.2 _ (h.short _ (mem_sdiff.mpr ⟨hi,hh⟩)) q hq he)

theorem minimal (hp : Private n s d) (h : Shape n s d D H)
    (ha : Full n (s \ H) d D a) : Minimal n s a := by
  intro b hn i hi j hj hm
  by_cases he : i = j
  · rw [he]
  let r := (n i).gcd (n j)
  have hr := common hp hi hj he
  let f := fun q : ↥D => q.val
  let g := fun q : ↥D => (f q).gcd r
  have hg : (spanOf f (∅ ∪ univ)).gcd r ∣ spanOf g univ :=
    gcd_union_cap (fun q => h.base.1 _ q.property) (by simp) (fun q hq => dvd_lcm hq)
  rw [empty_union,show spanOf f univ = d from (product_lcm h).symm,Nat.gcd_eq_right hr] at hg
  refine Nat.ModEq.of_dvd hg ((agree_lcm (n := g) (s := univ)).mp ?_)
  intro p _
  change b i ≡ b j [MOD p.val.gcd r]
  rcases slot h hi p.property with hu|hu
  · rcases slot h hj p.property with hv|hv
    · have hq : p.val ∣ r := Nat.dvd_gcd (hu.trans (Nat.gcd_dvd_left _ _))
        (hv.trans (Nat.gcd_dvd_left _ _))
      exact (read_back hp h ha hn p.property hi hj hu hv (hm.of_dvd hq)).of_dvd
        (Nat.gcd_dvd_left _ _)
    have hh : r ∣ Anchor.low n d j := Nat.dvd_gcd (Nat.gcd_dvd_right _ _) hr
    rw [(hv.of_dvd_left hh).symm.gcd_eq_one]
    simp [Nat.ModEq,Nat.mod_one]
  have hh : r ∣ Anchor.low n d i := Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hr
  rw [(hu.of_dvd_left hh).symm.gcd_eq_one]
  simp [Nat.ModEq,Nat.mod_one]

end
end Frontier.Abundant
