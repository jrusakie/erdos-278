import Frontier.Conflict.Prefix

/-! Fixing the suffix is stronger. Adding independent columns can
only shrink the union of minimal obstructions. All comparisons use
the same set of rows. -/
namespace Frontier.Conflict
open Finset Peel
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {n a b x y : I → ℕ}
variable {G H J C S T U : Edges I} {e : I × I} {i j : I} {d p : ℕ}

theorem fixed_iff (hn : ∀ i, 0 < n i) (hd : 0 < d) :
    (∀ a, Compact.Nested n univ (build n d x a) (build n d y a)) ↔
      state n d x ⊆ state n d y := by
  constructor
  · intro h
    have hh := nested.mp (h (fun _ => 0))
    rw [split hn hd,split hn hd] at hh
    rintro ⟨i,j⟩ he
    exact (mem_outcome.mp (hh (mem_outcome.mpr
      ⟨he,(mem_graph _ _ _ _).mpr (Nat.ModEq.refl _)⟩))).1
  intro h a
  apply nested.mpr
  rw [split hn hd,split hn hd]
  exact inter_subset_inter h Subset.rfl

theorem restrict_prefix (n : I → ℕ) (d : ℕ) (x : I → ℕ) (G : Edges I) :
    remain G n d x = G ∩ remain univ n d x := by
  ext ⟨i,j⟩
  rw [mem_inter,mem_remain,mem_remain]
  simp

theorem add_columns (hn : ∀ i, 0 < n i) (hd : 0 < d) (h : Better (rest n d) G H) :
    Better n G H := by
  intro a
  let x := fun i => a i % d
  have ha : Fits n d x a := fun i =>
    (Nat.mod_modEq _ _).symm.of_dvd (Nat.gcd_dvd_right _ _)
  obtain ⟨b,hb⟩ := realize hn hd ha H
  have hh : Better (rest n d) (remain G n d x) (remain H n d x) := by
    rw [restrict_prefix,restrict_prefix n d x H]
    exact context h _
  obtain ⟨c,hc⟩ := hh b
  refine ⟨build n d x c,?_⟩
  rw [split hn hd,← hb]
  exact hc

theorem fewer (hn : ∀ i, 0 < n i) (hd : 0 < d) (G : Edges I) :
    core n G ⊆ core (rest n d) G :=
  order.mp (add_columns hn hd (order.mpr Subset.rfl))

theorem additional (hn : ∀ i, 0 < n i) (hd : 0 < d) (G : Edges I) :
    core n (core (rest n d) G) = core n G := by
  exact Subset.antisymm (mono _ (within _ _)) (compare.mp (order.mpr (fewer hn hd G)))

end
end Frontier.Conflict
