import Frontier.Correct
import Mathlib.Data.Fintype.EquivFin

/-! Exact contents of the returned table, independent of the tree.
Any set of feasible lower representatives gives a bound on its width. -/
namespace Frontier
open Finset
variable {I : Type*} [DecidableEq I] {n : I → ℕ} {T : Plan I} {d : ℕ}

theorem apart_table (n : I → ℕ) (T : Plan I) (d : ℕ) :
    (table n T d).Pairwise (apart d) := by
  cases T <;> rw [table] <;> exact prune_apart _ _

theorem no_strict (n : I → ℕ) {x y : Entry I}
    (hx : x ∈ table n T d) (hy : y ∈ table n T d)
    (h : Below d y.vec x.vec) : x = y := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hy
  rcases lt_trichotomy i j with hl|he|hr
  · exact (((apart_table n T d).rel_get_of_lt hl).2 h).elim
  · rw [he]
  · exact (((apart_table n T d).rel_get_of_lt hr).1 h).elim

theorem minimal (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n T.rows)
    {x : Entry I} (hx : x ∈ table n T d) (a : I → ℕ)
    (h : Below d (profile n T.rows d a) x.vec) :
    Below d x.vec (profile n T.rows d a) := by
  obtain ⟨y,hy,he⟩ := complete hn T hd a
  exact (no_strict n hx hy (he.trans h)).symm ▸ he

theorem minimal_iff (hn : ∀ i, 0 < n i) (ht : T.Valid) (hd : d ∣ spanOf n T.rows)
    (a : I → ℕ) :
    (∃ x ∈ table n T d, x.vec = profile n T.rows d a) ↔
      ∀ b, Below d (profile n T.rows d b) (profile n T.rows d a) →
        Below d (profile n T.rows d a) (profile n T.rows d b) := by
  constructor
  · rintro ⟨x,hx,he⟩ b hb
    rw [← he] at hb ⊢
    exact minimal hn hd hx b hb
  · intro hm
    obtain ⟨x,hx,he⟩ := complete hn T hd a
    refine ⟨x,hx,?_⟩
    rw [sound hn T ht hd hx] at he ⊢
    funext z
    by_cases hz : z < d
    · exact le_antisymm (he _ hz) (hm _ he _ hz)
    · have hp := Nat.pos_of_dvd_of_pos hd (span_pos hn _)
      unfold profile
      rw [project_out hp hz,project_out hp hz]

theorem width_le {J : Type*} [Fintype J] (hn : ∀ i, 0 < n i)
    (ht : T.Valid) (hd : d ∣ spanOf n T.rows) (w : J → I → ℕ)
    (h : ∀ a, ∃ j, Below d (profile n T.rows d (w j)) (profile n T.rows d a)) :
    (table n T d).length ≤ Fintype.card J := by
  let l := table n T d
  have hc : ∀ i : Fin l.length, ∃ j, Below d (profile n T.rows d (w j)) (l.get i).vec := by
    intro i
    rw [sound hn T ht hd (l.get_mem i)]
    exact h _
  choose f hf using hc
  have hi : Function.Injective f := by
    intro i j he
    have hh : Below d (l.get i).vec (l.get j).vec :=
      (minimal hn hd (l.get_mem i) (w (f i)) (hf i)).trans (he.symm ▸ hf j)
    rcases lt_trichotomy i j with hl | h' | hr
    · exact (((apart_table n T d).rel_get_of_lt hl).1 hh).elim
    · exact h'
    · exact (((apart_table n T d).rel_get_of_lt hr).2 hh).elim
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hi

end Frontier
