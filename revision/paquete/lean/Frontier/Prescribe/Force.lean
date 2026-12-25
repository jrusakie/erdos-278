import Frontier.Prescribe.Density

/-! Any attainable pattern on the original moduli is forced after
decoration, with an arbitrarily distant continuation. -/
namespace Frontier.Prescribe
open Finset Orbit Menu
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {n p : I → ℕ}

def embed (n p : I → ℕ) (t : Finset ℕ) (i : I) : ↥(rows n p ∪ t) :=
  ⟨added n p i,mem_union_left _ (mem_image_of_mem _ (mem_univ i))⟩

def Extension (n p : I → ℕ) (k : ℕ) (t : Finset ℕ) :=
  (∀ i ∈ rows n p ∪ t, 0 < i) ∧ (∀ i ∈ t, k < i) ∧ spanOf id t ∈ t ∧
  Disjoint (rows n p) t ∧ (spanOf Family.size (rows n p)).gcd (spanOf id t) = spanOf n univ

def Forces (n p : I → ℕ) (a : I → ℤ) (t : Finset ℕ) :=
  ∀ b : ↥(rows n p ∪ t) → ℤ, den _ b →
    ∀ i j e, e ∣ n i → e ∣ n j →
      (a i ≡ a j [ZMOD e] ↔ b (embed n p t i) ≡ b (embed n p t j) [ZMOD e])

theorem Tags.force (h : Tags n p) (a : I → ℤ) (k : ℕ) :
    ∃ t, Extension n p k t ∧ Forces n p a t := by
  let z := Frontier.reduce n a
  let r (x) := if he : ∃ i, added n p i = x then z he.choose else 0
  have hr (i : I) : r (added n p i) = z i := by
    have hh : ∃ j, added n p j = added n p i := ⟨i,rfl⟩
    unfold r
    rw [dite_eq_left hh,h.injective hh.choose_spec]
  let P := spanOf Family.size (rows n p)
  obtain ⟨t,ht,hl,hd,hg,hw⟩ := prescribed h.separate r (P+k) (Nat.le_add_right _ _)
  have hn : ∀ i ∈ rows n p ∪ t, 0 < i := by
    intro x hx
    rcases mem_union.mp hx with hy|hy
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact h.positive i
    exact Nat.zero_lt_of_lt (ht x hy)
  refine ⟨t,⟨hn,fun _ hi => (Nat.le_add_left _ _).trans_lt (ht _ hi),hl,hd,hg⟩,?_⟩
  intro b hb i j e hi hj
  let A := rows n p ∪ t
  let m := fun i : ↥A => i.val
  let ι := embed n p t
  have hm : ∀ i, 0 < m i := fun i => hn _ i.property
  have hx (i) : nat A b (added n p i) = Frontier.reduce m b (ι i) := dite_eq_left (ι i).property
  have hu (i) : added n p i ∈ rows n p := mem_image_of_mem _ (mem_univ _)
  have he (i) : lowSize Family.size (spanOf n univ) (added n p i) = n i := by
    rw [lowSize,h.big,h.low]
  have hh := hw _ ((optimal hn b).mp hb) _ (hu i) _ (hu j) e
    ((he i).symm ▸ hi) ((he j).symm ▸ hj)
  have hi' : e ∣ m (ι i) := hi.trans (dvd_mul_right _ _)
  have hj' : e ∣ m (ι j) := hj.trans (dvd_mul_right _ _)
  rw [hr,hr,hx,hx] at hh
  exact (reduced_iff h.pos a i j hi hj).symm.trans
    (hh.trans (reduced_iff hm b (ι i) (ι j) hi' hj'))

theorem universal (hn : ∀ i, 0 < n i) :
    ∃ p : I → ℕ, Tags n p ∧ Function.Injective (added n p) ∧
      (∀ i j, i ≠ j → (added n p i).gcd (added n p j) = (n i).gcd (n j)) ∧
      ∀ a : I → ℤ, ∀ k, ∃ t, Extension n p k t ∧ Forces n p a t := by
  obtain ⟨p,hp⟩ := available hn
  exact ⟨p,hp,hp.injective,fun _ _ h => hp.gcd h,hp.force⟩

end
end Frontier.Prescribe
