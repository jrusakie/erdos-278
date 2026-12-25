import Frontier.Sieve.Move

/-! Legal moves commute in the sense relevant to exhaustion.
Every run retains every already stable subgraph. -/
namespace Frontier.Sieve
open Finset Peel
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {n a b : I → ℕ} {G H : Edges I}
variable {i j u v : I} {d p k r s w h : ℕ} {x : I × ℕ}
open Conflict
variable {M : Finset (I × ℕ)}

def Stable (n : I → ℕ) (M : Finset (I × ℕ)) (G : Edges I) :=
  ∀ x ∈ M, step n G x = G

def select (n : I → ℕ) (M : Finset (I × ℕ)) (G : Edges I) :=
  M.filter fun x => step n G x ≠ G

theorem shrink (n : I → ℕ) (G : Edges I) (x : I × ℕ) : step n G x ⊆ G := by
  rw [step]
  split
  · exact filter_subset _ _
  exact Subset.rfl

theorem proper (hx : x ∈ select n M G) :
    safe n G x.1 x.2 ∧ step n G x = erase n G x.1 x.2 ∧ (step n G x).card < G.card := by
  have he := (mem_filter.mp hx).2
  have hs : safe n G x.1 x.2 := by
    by_contra ht
    exact he (ite_eq_right ht)
  exact ⟨hs,ite_eq_left hs,card_lt_card ⟨shrink n G x,fun hh => he (Subset.antisymm (shrink n G x) hh)⟩⟩

theorem mono (n : I → ℕ) (h : H ⊆ G) (x : I × ℕ) : step n H x ⊆ step n G x := by
  by_cases hs : safe n G x.1 x.2
  · have hl : loose n H x.1 x.2 ⊆ loose n G x.1 x.2 := by
      intro j hj
      obtain ⟨he,hg⟩ := mem_loose.mp hj
      exact mem_loose.mpr ⟨h he,hg⟩
    have hu : safe n H x.1 x.2 := fun j hj => (card_le_card hl).trans_lt (hs j (hl hj))
    rw [step,step,ite_eq_left hu,ite_eq_left hs]
    exact filter_subset_filter _ h
  rw [show step n G x = G from ite_eq_right hs]
  exact (shrink _ _ _).trans h

theorem preserved (h : H ⊆ G) (hH : Stable n M H) (hx : x ∈ select n M G) :
    H ⊆ step n G x := by
  have hh := mono n h x
  rwa [hH x (mem_filter.mp hx).1] at hh

theorem stuck (h : ¬ (select n M G).Nonempty) : Stable n M G :=
  fun x hx => by_contra fun ht => h ⟨x,mem_filter.mpr ⟨hx,ht⟩⟩

theorem blocked (h : Stable n M G) (hx : (i,d) ∈ M) (hj : j ∈ loose n G i d) :
    ∃ k ∈ loose n G i d, edge n i k / (edge n i k).gcd d ≤ (loose n G i d).card := by
  by_contra ht
  have hs : safe n G i d :=
    fun k hk => lt_of_not_ge (fun hh => ht ⟨k,hk,hh⟩)
  have he : (i,j) ∈ step n G (i,d) := (h _ hx).symm ▸ (mem_loose.mp hj).1
  rw [step,ite_eq_left hs] at he
  exact (mem_loose.mp hj).2 ((mem_erase.mp he).2 (Or.inl rfl))

end
end Frontier.Sieve
