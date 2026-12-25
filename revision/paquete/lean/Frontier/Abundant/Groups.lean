import Frontier.Abundant.Minimal

/-! The selected anchors are obtained by comparisons of private
factors in each short group. No choice of a residue is required. -/
namespace Frontier.Abundant
open Finset Orbit Anchor
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
variable {H : Finset I} {D : Finset ℕ} {M : ℕ}
structure Groups (n : I → ℕ) (s H : Finset I) (d : ℕ) (D : Finset ℕ) : Prop where
  shape : Shape n s d D H
  big : ∀ q ∈ D, 1 < q
  size : ∀ q ∈ D, (group n (s \ H) d q).card = q

def strong (n : I → ℕ) (s H : Finset I) (d q : ℕ) :=
  let T := group n (s \ H) d q
  T.filter fun j => ∃ k ∈ T, rest n d j < rest n d k

theorem smaller (hi : i ∈ strong n s H d q) :
    i ∈ s \ H ∧ Anchor.low n d i = q :=
  mem_filter.mp (mem_filter.mp hi).1

theorem apart (h : Groups n s H d D) (hq : q ∈ D) {t : ℕ} (ht : t ∈ D)
    (hu : q ∣ t) : q = t := by
  by_contra hn
  have he := (h.shape.base.2 _ hq _ ht hn).gcd_eq_one
  rw [Nat.gcd_eq_left hu] at he
  exact (h.big _ hq).ne' he

theorem weak (hp : Private n s d) (h : Groups n s H d D) (hq : q ∈ D) :
    ∃ w ∈ group n (s \ H) d q,
      strong n s H d q = (group n (s \ H) d q).erase w ∧
        ∀ j ∈ strong n s H d q, rest n d j < rest n d w := by
  let T := group n (s \ H) d q
  have ht : T.Nonempty := card_pos.mp ((h.shape.base.1 q hq).trans_eq (h.size q hq).symm)
  obtain ⟨w,hw,hh⟩ := exists_max_image T (rest n d) ht
  have hu : ∀ i ∈ T, i ≠ w → rest n d i < rest n d w := by
    intro i hi hn
    exact lt_of_le_of_ne (hh i hi) (fun he => hn (hp.inj
      (sdiff_subset (mem_filter.mp hi).1) (sdiff_subset (mem_filter.mp hw).1) he))
  have he : strong n s H d q = T.erase w := by
    ext i
    constructor
    · intro hi
      obtain ⟨hi',j,hj,hij⟩ := mem_filter.mp hi
      exact mem_erase.mpr ⟨fun he => (hij.trans_le (hh _ hj)).ne (congrArg _ he),hi'⟩
    intro hi
    obtain ⟨hn,hi'⟩ := mem_erase.mp hi
    exact mem_filter.mpr ⟨hi',w,hw,hu i hi' hn⟩
  refine ⟨w,hw,he,?_⟩
  rw [he]
  exact fun j hj => hu _ (mem_erase.mp hj).2 (mem_erase.mp hj).1

theorem nonlong (q : ℕ) : Disjoint (strong n s H d q) H :=
  disjoint_left.mpr fun _ hi => (mem_sdiff.mp (smaller hi).1).2

end
end Frontier.Abundant
