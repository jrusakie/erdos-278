import Frontier.Bags.Owner

/-! No separate degeneracy assumption is needed. The supplied
tree itself certifies the required bound on every induced graph. -/
namespace Frontier.Bags
open Finset Sieve
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c : I → ℕ} {S A B U V : Finset I}
variable {F K : Finset (Finset I)} {i j : I} {d r p q t h w : ℕ}
open Frontier.Bags.Tree
variable {T L R : Tree I} {G : Peel.Edges I}
variable [Fintype I]

theorem pair_cell (hs : Peel.Simple G) (he : (i,j) ∈ G) : ({i,j} : Finset I) ∈ cells G := by
  refine mem_cells.mpr ⟨⟨i,mem_insert_self _ _⟩,?_⟩
  rintro ⟨u,v⟩ h
  obtain ⟨hu,hv,hh⟩ := mem_offDiag.mp h
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · exact (hh rfl).elim
  · exact he
  · exact (hs _ _ he).2
  exact (hh rfl).elim

omit [Fintype I] in
theorem outgoing (hw : Small w T) (S : Finset I) :
    ∑ i ∈ S, (S.filter fun j => j ∈ arcs T i).card ≤ S.card*w := by
  have hh (i : I) (_ : i ∈ S) : (S.filter fun j => j ∈ arcs T i).card ≤ w := by
    rw [filter_mem_eq_inter]
    exact (card_le_card inter_subset_right).trans (few hw i)
  simpa only [sum_const,smul_eq_mul] using sum_le_sum hh

omit [Fintype I] in
theorem incoming (hw : Small w T) (S : Finset I) :
    ∑ i ∈ S, (S.filter fun j => i ∈ arcs T j).card ≤ S.card*w := by
  have hh := outgoing hw S
  simp only [card_filter] at *
  rw [sum_comm]
  exact hh

theorem sparse (hs : Peel.Simple G) (ht : Valid T) (hw : Small w T)
    (he : cells G ⊆ terms T) : Thin G w := by
  intro S
  have hh (i : I) (_ : i ∈ S) :
      (Peel.near G i ∩ S).card ≤
        (S.filter fun j => j ∈ arcs T i).card + (S.filter fun j => i ∈ arcs T j).card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro j hj
    obtain ⟨ha,hb⟩ := mem_inter.mp hj
    have hu := Peel.mem_near.mp ha
    have hc := charges ht (he (pair_cell hs hu)) (mem_insert_self _ _)
      (mem_insert_of_mem (mem_singleton_self _)) (hs i j hu).1
    exact mem_union.mpr (hc.imp (fun h => mem_filter.mpr ⟨hb,h⟩)
      (fun h => mem_filter.mpr ⟨hb,h⟩))
  have hg := sum_le_sum hh
  rw [sum_add_distrib] at hg
  exact (hg.trans (Nat.add_le_add (outgoing hw S) (incoming hw S))).trans_eq (by ring)

theorem divisors (hn : ∀ i, 0 < n i) (ht : Valid T) (he : cells (net n) ⊆ terms T)
    (hv : (i,j) ∈ net n) :
    edge n i j ∣ ceiling (Fintype.card I) (width T) :=
  common hn (sparse (stable hn).1 ht ((sized _ _).mpr le_rfl) he) hv

end
end Frontier.Bags
