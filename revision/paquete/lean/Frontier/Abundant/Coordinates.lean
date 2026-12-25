import Frontier.Abundant.Groups
import Frontier.Abundant.Margin

/-! A weak row and the long rows are precisely the other users.
The numerical size bounds imply the entire frame of optimality. -/
namespace Frontier.Abundant
open Finset Orbit Anchor
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
variable {H : Finset I} {D : Finset ℕ} {M : ℕ}
theorem remaining (h : Groups n s H d D) (hq : q ∈ D)
    (hi : i ∈ group n (s \ H) d q)
    (he : strong n s H d q = (group n (s \ H) d q).erase i) :
    others n s d q (strong n s H d q) = insert i H := by
  ext j
  constructor
  · intro hj
    obtain ⟨hj',hu,hv⟩ := mem_filter.mp hj
    by_cases hw : j ∈ H
    · exact mem_insert_of_mem hw
    have hh := mem_sdiff.mpr ⟨hj',hw⟩
    have hl := apart h hq (h.shape.short _ hh) hu
    apply mem_insert.mpr
    left
    by_contra hn
    rw [he] at hv
    exact hv (mem_erase.mpr ⟨hn,mem_filter.mpr ⟨hh,hl.symm⟩⟩)
  intro hj
  rw [he]
  rcases mem_insert.mp hj with rfl|hw
  · obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨sdiff_subset h₁,dvd_of_eq h₂.symm,notMem_erase _ _⟩
  refine mem_filter.mpr ⟨h.shape.subset hw,?_,?_⟩
  · rw [h.shape.full _ hw,h.shape.total]
    exact dvd_prod_of_mem _ hq
  exact fun ht => (mem_sdiff.mp (mem_filter.mp (mem_erase.mp ht).2).1).2 hw

theorem frame (hp : Private n s d) (h : Groups n s H d D)
    (hs : ∀ i ∈ s \ H, rest n d i ≤ M)
    (hl : ∀ k ∈ H, H.card * M^2 < rest n d k) :
    Frame n s d D (strong n s H d) := by
  have hc : ∀ q ∈ D, (strong n s H d q).card + 1 = q := by
    intro q hq
    obtain ⟨i,hi,he,_⟩ := weak hp h hq
    rw [he,card_erase_add_one hi,h.size q hq]
  refine ⟨?_,hc,product_lcm h.shape,fun _ hq _ ht => apart h hq ht⟩
  intro q hq
  have hv := hc q hq
  have hd : q ∣ d := by rw [h.shape.total]; exact dvd_prod_of_mem _ hq
  refine ⟨h.big q hq,hd,fun _ hi => slot h.shape hi hq,fun _ hi => sdiff_subset (smaller hi).1,
    fun _ hi => (smaller hi).2,by omega,?_⟩
  intro j hj k _
  obtain ⟨i,hi,he,hu⟩ := weak hp h hq
  have hp' := (mem_filter.mp hi).1
  rw [remaining h hq hi he,show q - (strong n s H d q).card = 1 by omega,spread_one]
  exact (dominates hp (sdiff_subset (smaller hj).1) (mem_sdiff.mp hp').2
    (hu _ hj) (hs i hp') hl).erase k

end
end Frontier.Abundant
