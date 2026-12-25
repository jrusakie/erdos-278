import Frontier.Abundant.Groups

/-! Recover the shared period, the long rows and the list of
coordinates deterministically from the moduli by gcd computations. -/
namespace Frontier.Abundant
open Finset Orbit Anchor
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
variable {H : Finset I} {D : Finset ℕ} {M : ℕ}
def shared (n : I → ℕ) (s : Finset I) :=
  s.sup fun i => (s.erase i).sup fun j => (n i).gcd (n j)

def longRows (n : I → ℕ) (s : Finset I) :=
  s.filter fun i => Anchor.low n (shared n s) i = shared n s

def columns (n : I → ℕ) (s : Finset I) :=
  (s \ longRows n s).image (Anchor.low n (shared n s))

theorem recover_d (hp : Private n s d) (h : Shape n s d D H) (hh : 1 < H.card) :
    shared n s = d := by
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro i hi
    apply Finset.sup_le
    intro j hj
    exact Nat.le_of_dvd hp.dpos
      (common hp hi (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)
  obtain ⟨i,hi,j,hj,hn⟩ := one_lt_card.mp hh
  have hd (i : I) (hi : i ∈ H) : d ∣ n i :=
    (h.full _ hi).symm ▸ (show Anchor.low n d i ∣ n i from Nat.gcd_dvd_left _ _)
  have he : d ≤ (n i).gcd (n j) := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (hp.pos i))
    (Nat.dvd_gcd (hd _ hi) (hd _ hj))
  exact he.trans ((le_sup (s := s.erase i) (f := fun z => (n i).gcd (n z))
    (mem_erase.mpr ⟨hn.symm,h.subset hj⟩)).trans
    (le_sup (f := fun i => (s.erase i).sup fun j => (n i).gcd (n j)) (h.subset hi)))

theorem proper (h : Groups n s H d D) (hw : 1 < D.card) : d ∉ D := by
  intro hd
  have he (q : ℕ) (hq : q ∈ D) : q = d := by
    refine apart h hq hd ?_
    rw [h.shape.total]
    exact dvd_prod_of_mem _ hq
  obtain ⟨q,hq,t,ht,hn⟩ := one_lt_card.mp hw
  exact hn ((he q hq).trans (he t ht).symm)

theorem read_off (hp : Private n s d) (h : Groups n s H d D)
    (hh : 1 < H.card) (hw : 1 < D.card) :
    shared n s = d ∧ longRows n s = H ∧ columns n s = D := by
  have hd := recover_d hp h.shape hh
  have hl : longRows n s = H := by
    rw [longRows,hd]
    ext i
    rw [mem_filter]
    refine ⟨?_,fun hi => ⟨h.shape.subset hi,h.shape.full _ hi⟩⟩
    rintro ⟨hi,he⟩
    by_contra hn
    exact proper h hw (he ▸ h.shape.short _ (mem_sdiff.mpr ⟨hi,hn⟩))
  refine ⟨hd,hl,?_⟩
  rw [columns,hl,hd]
  apply Finset.Subset.antisymm (image_subset_iff.mpr h.shape.short)
  intro q hq
  obtain ⟨i,hi⟩ := card_pos.mp ((h.shape.base.1 _ hq).trans_eq (h.size q hq).symm)
  exact mem_image.mpr ⟨i,mem_filter.mp hi⟩

end
end Frontier.Abundant
