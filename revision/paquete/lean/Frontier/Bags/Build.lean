import Frontier.Bags.Fill
import Frontier.Bags.Maximum

/-! Any ordering of the rows supplies a valid decomposition,
with width the largest number of later neighbours after fill. -/
namespace Frontier.Bags
open Finset Sieve
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c : I → ℕ} {S A B U V : Finset I}
variable {F K : Finset (Finset I)} {i j : I} {d r p q t h w : ℕ}
open Frontier.Bags.Tree
variable {T L R : Tree I} {G : Peel.Edges I}
variable {Y Z : Tree I}
open Peel
variable {H : Edges I} {l : List I}

structure Built (G H : Edges I) (l : List I) (T : Tree I) : Prop where
  ok : Valid T
  span : scope T = l.toFinset
  allTerms : terms T = within G l.toFinset
  size : width T = induced H l
  count : nodes T = 2*l.length+1
  room : ∀ A ⊆ l.toFinset, A.offDiag ⊆ H → containsSet A T

theorem built (hl : l.Nodup) (hh : G ⊆ H) : Built G H l (build G H l) := by
  induction l generalizing H with
  | nil =>
    rw [build]
    refine ⟨fun _ h => (notMem_empty _ h).elim,by simp [scope],?_,rfl,rfl,fun _ h _ => ?_⟩
    · ext A
      rw [terms,inside,List.toFinset_nil]
      exact ⟨fun h => (notMem_empty _ h).elim,
        fun h => (not_nonempty_empty (h.2.1.mono h.1)).elim⟩
    simpa only [containsSet,List.toFinset_nil] using h
  | cons i l ih =>
    let U := links H i l.toFinset
    let Z := tip (insert i U) (takeAt G i U)
    let T := build G (fill H U) l
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have hu : i ∉ l.toFinset := by simpa using hi
    have hv : i ∉ U := fun h => hu (links_sub H i _ h)
    have ht : Built G (fill H U) l T := ih hl (hh.trans subset_union_left)
    have hm : containsSet U T := ht.room U (links_sub _ _ _) subset_union_right
    have hd : Disjoint (terms T) (takeAt G i U) := by
      rw [ht.allTerms]; exact separates hu _ _
    have hf (V) (he : V ∈ takeAt G i U) : V ⊆ insert i U :=
      (inside.mp (mem_filter.mp he).1).1
    have hs : scope T ∩ insert i U ⊆ U := by
      rw [ht.span]
      intro j hj
      obtain ⟨hx,hy⟩ := mem_inter.mp hj
      exact (mem_insert.mp hy).resolve_left (by rintro rfl; exact hu hx)
    have hz : Graft T Z (plant U (insert i U) (takeAt G i U) T) := planted ht.ok hm hd hf hs
    rw [build]
    refine ⟨hz.ok,hz.span.trans ?_,hz.allTerms.trans ?_,hz.size.trans ?_,hz.count.trans ?_,?_⟩
    · rw [ht.span,List.toFinset_cons]
      exact all_later _ _ _
    · rw [ht.allTerms,List.toFinset_cons]
      exact collected _ _ hh
    · rw [ht.size]
      change max _ ((insert i U).card - 1) = max U.card _
      rw [card_insert_of_notMem hv,Nat.add_sub_cancel,max_comm]
    · rw [ht.count,List.length_cons]
      change 2*l.length+1+1+1 = _
      omega
    intro A ha he
    rw [List.toFinset_cons] at ha
    apply (hz.sets A).mpr
    by_cases hc : i ∈ A
    · exact Or.inr (internal ha he hc)
    exact Or.inl (ht.room A (fun j hj => (mem_insert.mp (ha hj)).resolve_left
      (by rintro rfl; exact hc hj)) (he.trans subset_union_left))

variable [Fintype I]

def plan (n : I → ℕ) (l : List I) := build (net n) (net n) l

theorem ready (n : I → ℕ) (hl : l.Nodup) (hu : l.toFinset = univ) :
    Ready n (plan n l) ∧ width (plan n l) = induced (net n) l ∧
    nodes (plan n l) = 2*Fintype.card I+1 := by
  have ht := built hl (Subset.rfl : net n ⊆ net n)
  refine ⟨⟨ht.ok,ht.allTerms.trans ?_⟩,ht.size,ht.count.trans ?_⟩
  · rw [hu]; rfl
  rw [← List.toFinset_card_of_nodup hl,hu,card_univ]

end
end Frontier.Bags
