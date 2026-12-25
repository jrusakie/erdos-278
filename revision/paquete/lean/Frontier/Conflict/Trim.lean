import Frontier.Conflict.Fixed

/-! A cheap simultaneous deletion before computing any suffix menu.
Repeated applications, in any prime order, preserve the exact key. -/
namespace Frontier.Conflict
open Finset Peel
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {n a b x y : I → ℕ}
variable {G H J C S T U : Edges I} {e : I × I} {i j : I} {d p : ℕ}

def trim (n : I → ℕ) (p : ℕ) (G : Edges I) :=
  let A := Peel.active G n p
  let V := heavy A p
  G.filter fun e => e ∈ A → e.1 ∈ V ∧ e.2 ∈ V

theorem mem_trim : (i,j) ∈ trim n p G ↔ (i,j) ∈ G ∧
    ((i,j) ∈ Peel.active G n p → i ∈ heavy (Peel.active G n p) p ∧ j ∈ heavy (Peel.active G n p) p) :=
  mem_filter

theorem trimmed (hG : Simple G) (n : I → ℕ) (p : ℕ) : Simple (trim n p G) := by
  intro i j h
  obtain ⟨he,hh⟩ := mem_trim.mp h
  refine ⟨(hG i j he).1,mem_trim.mpr ⟨(hG i j he).2,?_⟩⟩
  exact fun ha => (hh ((active_simple hG n p j i ha).2)).symm

theorem delete (hn : ∀ i, 0 < n i) (hp : p.Prime) (hG : Simple G) :
    Better n G (trim n p G) := by
  intro a
  let x := fun i => a i % p
  let A := Peel.active G n p
  let u := finish A p x
  have hs : Simple A := active_simple hG n p
  have ha : Fits n p x a := fun i =>
    (Nat.mod_modEq _ _).symm.of_dvd (Nat.gcd_dvd_right _ _)
  have hx : Bounded p x := fun _ => Nat.mod_lt _ hp.pos
  have hu := finish_spec hs hx
  have hsub : separated A x ⊆ separated A u := keep hs hx (fun _ _ => rfl)
  obtain ⟨b,hb⟩ := realize hn hp.pos ha G
  rw [remain_digit hp hx] at hb
  refine ⟨build n p u b,?_⟩
  rw [split hn hp.pos,remain_digit hp hu.1]
  rintro ⟨i,j⟩ he
  obtain ⟨hw,hf⟩ := mem_outcome.mp he
  obtain ⟨hg,hv⟩ := mem_sdiff.mp hw
  have ht := hb.subset (mem_outcome.mpr
    ⟨mem_sdiff.mpr ⟨hg,fun hh => hv (hsub hh)⟩,hf⟩)
  refine mem_outcome.mpr ⟨mem_trim.mpr ⟨hg,?_⟩,(mem_outcome.mp ht).2⟩
  intro h
  constructor
  · by_contra hi
    exact hv (mem_sep.mpr ⟨h,hu.2.2 i hi j h⟩)
  by_contra hj
  exact hv (mem_sep.mpr ⟨h,(hu.2.2 j hj i (hs i j h).2).symm⟩)

theorem trim_exact (hn : ∀ i, 0 < n i) (hp : p.Prime) (hG : Simple G) :
    core n (trim n p G) = core n G :=
  Subset.antisymm (mono _ (filter_subset _ _)) (compare.mp (delete hn hp hG))

theorem degree (hn : ∀ i, 0 < n i) (hp : p.Prime) (hG : Simple G)
    (he : (i,j) ∈ core n G) (hd : p ∣ (n i).gcd (n j)) :
    p ≤ (near (Peel.active G n p) i).card := by
  have ht := mem_trim.mp (order.mp (delete hn hp hG) he)
  exact (mem_filter.mp (ht.2 (mem_filter.mpr ⟨ht.1,hd⟩)).1).2

end
end Frontier.Conflict
