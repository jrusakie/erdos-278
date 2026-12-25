import Frontier.Anchor.Closed
import Frontier.Orbit.Recover

/-! A group of q short rows distinguishes every letter modulo q.
Completeness is expressed on the short rows alone. -/
namespace Frontier.Abundant
open Finset Orbit Anchor
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
variable {H : Finset I} {D : Finset ℕ} {M : ℕ}
def group (n : I → ℕ) (A : Finset I) (d q : ℕ) :=
  A.filter (fun i => Anchor.low n d i = q)

structure Full (n : I → ℕ) (A : Finset I) (d : ℕ) (D : Finset ℕ) (a : I → ℕ) : Prop where
  size : ∀ q ∈ D, (group n A d q).card = q
  rigid : ∀ q ∈ D, Set.InjOn (fun i => a i % q) (↑(group n A d q) : Set I)

theorem Full.read (h : Full n A d D a) (hq : q ∈ D) (hp : 0 < q) (x : ℕ) :
    ∃ i ∈ A, Anchor.low n d i = q ∧ x ≡ a i [MOD q] := by
  let g := group n A d q
  have he : g.image (fun i => a i % q) = range q := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ =>
      mem_range.mpr (Nat.mod_lt _ hp)) ?_
    rw [card_range,card_image_of_injOn (h.rigid q hq),h.size q hq]
  have hm : x % q ∈ g.image (fun i => a i % q) := he ▸ mem_range.mpr (Nat.mod_lt x hp)
  obtain ⟨i,hi,hh⟩ := mem_image.mp hm
  exact ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2,hh.symm⟩

theorem product_lcm (h : Shape n s d D H) :
    d = spanOf (fun i : ↥D => i.val) univ := by
  rw [h.total,show spanOf (fun i : ↥D => i.val) univ = ∏ i : ↥D, i.val from
    lcm_eq_prod (fun i _ j _ hn => h.base.2 _ i.property _ j.property
      (fun he => hn (Subtype.ext he)))]
  exact (prod_attach D (fun q => q)).symm

theorem short_private (hp : Private n s d) (h : Shape n s d D H)
    (ha : Full n (s \ H) d D a) : Private n (s \ H) d := by
  have hs : s \ H ⊆ s := sdiff_subset
  refine ⟨hp.pos,?_,fun i hi => hp.large i (hs hi),
    fun i hi j hj => hp.sep _ (hs hi) _ (hs hj)⟩
  rw [product_lcm h]
  refine lcm_dvd fun q _ => ?_
  obtain ⟨i,hi,he,_⟩ := ha.read q.property (h.base.1 _ q.property) 0
  exact dvd_trans (show q.val ∣ n i from he ▸ Nat.gcd_dvd_left _ _) (dvd_lcm hi)

end
end Frontier.Abundant
