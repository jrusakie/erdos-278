import Frontier.Bags.Local

/-! Each arbitrary assignment has a no-worse entry with the
same bag pattern. Thus no query made at a join can fail. -/
namespace Frontier.Bags
open Finset Sieve
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c : I → ℕ} {S A B U V : Finset I}
variable {F K : Finset (Finset I)} {i j : I} {d r p q t h w : ℕ}
open Frontier.Bags.Tree
variable {T L R : Tree I} {G : Peel.Edges I}
variable [Fintype I] {C : List (Item I)}

def Dominates (n : I → ℕ) (q : ℕ) (T : Tree I) (C : List (Item I)) :=
  ∀ a, ∃ x ∈ C, Equal q (bag T) a x.1 ∧ sumOn n a (terms T) ≤ x.2

theorem query (ha : Dominates n q T C) (hx : Equal q S a b) :
    let y := ask q (S ∩ bag T) b C
    y ∈ C ∧ Equal q (S ∩ bag T) b y.1 ∧ sumOn n a (terms T) ≤ y.2 := by
  obtain ⟨x,hm,he,hu⟩ := ha a
  obtain ⟨hv,hh,hc⟩ := wins hm ((hx.symm.restrict inter_subset_left).trans
    (he.restrict inter_subset_right))
  exact ⟨hv,hh,hu.trans hc⟩

theorem complete (ht : Valid T) (hf : Fits n (Sieve.alphabet r h) (terms T)) :
    Dominates n (Sieve.alphabet r h) T (grid n r h T) := by
  induction T with
  | tip S F =>
    intro a
    obtain ⟨b,hb,he⟩ := available S r h a
    rw [grid]
    exact ⟨_,List.mem_map.mpr ⟨b,hb,rfl⟩,he,(same_cost hf ht he).le⟩
  | join S L R hl hr =>
    intro a
    obtain ⟨b,hb,he⟩ := available S r h a
    have hu := query (hl ht.1 (hf.restrict subset_union_left)) he
    have hv := query (hr ht.2.1 (hf.restrict subset_union_right)) he
    rw [grid]
    refine ⟨_,List.mem_map.mpr ⟨b,hb,rfl⟩,he,?_⟩
    rw [cost_join ht]
    exact add_le_add hu.2.2 hv.2.2

theorem maximal (ht : Valid T) (hf : Fits n (Sieve.alphabet r h) (terms T)) (a : I → ℕ) :
    chosen n r h T ∈ grid n r h T ∧ sumOn n a (terms T) ≤ (chosen n r h T).2 := by
  have he : Equal (Sieve.alphabet r h) ∅ a (fun _ => 0) :=
    fun i hi => (notMem_empty i hi).elim
  have hh := query (complete ht hf) he
  simp only [empty_inter] at hh
  exact ⟨hh.1,hh.2.2⟩

end
end Frontier.Bags
