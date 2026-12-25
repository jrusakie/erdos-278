import Frontier.Sieve.Output
import Frontier.Compact.Search

/-! Local contributions on the terminal graph. This evaluation
has no terms at noncliques of the graph, even if an arbitrary
intermediate label tuple happens to have additional meetings. -/
namespace Frontier.Sieve
open Finset Peel
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {n a b : I → ℕ} {G H : Edges I}
variable {i j u v : I} {d p k r s w h : ℕ} {x : I × ℕ}
open Compact Conflict
variable {T : Finset I} {F : Finset (Finset I)}

def cells (G : Edges I) :=
  (univ : Finset I).powerset.filter fun T => T.Nonempty ∧ T.offDiag ⊆ G

def part (n a : I → ℕ) (T : Finset I) : ℤ :=
  (-1:ℤ)^(T.card+1) * (term n univ T a : ℤ)

def sumOn (n a : I → ℕ) (F : Finset (Finset I)) : ℤ := ∑ T ∈ F, part n a T

theorem mem_cells : T ∈ cells G ↔ T.Nonempty ∧ T.offDiag ⊆ G := by
  simp [cells]

theorem present (n a : I → ℕ) (T : Finset I) :
    (∀ i ∈ T, ∀ j ∈ T, a i ≡ a j [MOD (n i).gcd (n j)]) ↔ T.offDiag ⊆ graph n a := by
  constructor
  · rintro h ⟨i,j⟩ he
    obtain ⟨hi,hj,_⟩ := mem_offDiag.mp he
    exact (mem_graph _ _ _ _).mpr (h i hi j hj)
  intro h i hi j hj
  by_cases he : i=j
  · subst j; exact Nat.ModEq.refl _
  exact (mem_graph _ _ _ _).mp (h (mem_offDiag.mpr ⟨hi,hj,he⟩))

theorem after (hn : ∀ i, 0 < n i) (a : I → ℕ) (T : Finset I) :
    T.offDiag ⊆ graph n (lift n a) ↔ T.offDiag ⊆ net n ∧ T.offDiag ⊆ graph n a := by
  have hh : T.offDiag ⊆ (univ : Finset I).offDiag := by
    rintro ⟨i,j⟩ he
    exact mem_offDiag.mpr ⟨mem_univ _,mem_univ _,(mem_offDiag.mp he).2.2⟩
  have ht := exact_lift hn a
  unfold outcome at ht
  rw [← subset_inter_iff,← ht,subset_inter_iff]
  tauto

theorem price (hn : ∀ i, 0 < n i) (a : I → ℕ) (T : Finset I) :
    part n (lift n a) T = if T.offDiag ⊆ net n then part n a T else 0 := by
  simp only [part,term,present,after hn]
  by_cases hh : T.offDiag ⊆ net n <;> simp [hh]

theorem counted (hn : ∀ i, 0 < n i) (a : I → ℕ) :
    sumOn n a (cells (net n)) = (count n (fun i => (lift n a i : ℤ)) : ℤ) := by
  let V := (univ : Finset I).powerset.filter (·.Nonempty)
  have he : cells (net n) ⊆ V := fun t ht =>
    mem_filter.mpr ⟨(mem_filter.mp ht).1,(mem_cells.mp ht).1⟩
  rw [← count_volume hn]
  change sumOn n a _ = sumOn n (lift n a) V
  have hu : sumOn n a (cells (net n)) = sumOn n (lift n a) (cells (net n)) := by
    apply sum_congr rfl
    intro t ht
    rw [price hn,ite_eq_left (mem_cells.mp ht).2]
  rw [hu]
  apply sum_subset he
  intro t ht hh
  rw [price hn,ite_eq_right (fun hs => hh (mem_cells.mpr ⟨(mem_filter.mp ht).2,hs⟩))]

theorem upper (hn : ∀ i, 0 < n i) (a : I → ℤ) :
    (count n a : ℤ) ≤ sumOn n (reduce n a) (cells (net n)) := by
  rw [counted hn,← count_volume hn,measure hn,count_area hn]
  exact_mod_cast Compact.transfer hn (improves hn (reduce n a))

end
end Frontier.Sieve
