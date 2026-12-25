import Frontier.Peel.Light

/-! Local improvement of a proposed column. The maximal extension in
this proof is not searched for by the generator. -/
namespace Frontier.Peel
open Finset
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {G : Edges I} {p : ℕ} {a b : I → ℕ} {i j : I}

def Rich (G : Edges I) (p : ℕ) (a : I → ℕ) :=
  ∀ i ∈ heavy G p, p-1 ≤ (near (separated G a) i).card

omit [Fintype I] in
theorem mem_sep : (i,j) ∈ separated G a ↔ (i,j) ∈ G ∧ a i ≠ a j := by
  simp [separated]

theorem improve (hG : Simple G) (ha : Bounded p a) (hi : i ∈ heavy G p)
    (h : (near (separated G a) i).card < p-1) :
    ∃ b, Bounded p b ∧ separated G a ⊂ separated G b := by
  let S := near (separated G a) i
  have hc : (insert (a i) (S.image a)).card < p := by
    have := (card_insert_le (a i) (S.image a)).trans (Nat.add_le_add_right card_image_le 1)
    change S.card < p-1 at h
    omega
  have hh : ¬ range p ⊆ insert (a i) (S.image a) := fun hs =>
    hc.not_ge (by simpa only [card_range] using card_le_card hs)
  obtain ⟨c,hc,hc'⟩ := not_subset.mp hh
  have hfree (j) (hj : (i,j) ∈ G) : c ≠ a j := by
    rintro rfl
    by_cases he : a i = a j
    · exact hc' (mem_insert.mpr (.inl he.symm))
    exact hc' (mem_insert.mpr (.inr (mem_image.mpr
      ⟨j,mem_near.mpr (mem_sep.mpr ⟨hj,he⟩),rfl⟩)))
  have ht : ¬ near G i ⊆ S := by
    intro hs
    have hm : p ≤ (near G i).card := (mem_filter.mp hi).2
    have := hm.trans (card_le_card hs)
    change S.card < p-1 at h
    omega
  obtain ⟨j,hj,hj'⟩ := not_subset.mp ht
  let b := Function.update a i c
  have adj (x) (hx : (i,x) ∈ G) : b i ≠ b x := by
    rw [show b = Function.update a i c from rfl,Function.update_self,
      Function.update_of_ne (hG i x hx).1.symm]
    exact hfree x hx
  refine ⟨b,?_,?_,?_⟩
  · intro j
    by_cases he : j = i
    · subst j; simpa [b] using mem_range.mp hc
    · rw [show b = Function.update a i c from rfl,Function.update_of_ne he]
      exact ha j
  · rintro ⟨x,y⟩ hxy
    obtain ⟨hm,hd⟩ := mem_sep.mp hxy
    refine mem_sep.mpr ⟨hm,?_⟩
    by_cases hx : x = i
    · subst x; exact adj y hm
    by_cases hy : y = i
    · subst y; exact (adj x (hG x i hm).2).symm
    rw [show b = Function.update a i c from rfl,Function.update_of_ne hx,Function.update_of_ne hy]
    exact hd
  · intro hs
    exact hj' (mem_near.mpr (hs (mem_sep.mpr ⟨mem_near.mp hj,adj j (mem_near.mp hj)⟩)))

theorem rich_extension (hG : Simple G) (hp : 0 < p) (ha : Bounded p a) :
    ∃ b, Bounded p b ∧ separated G a ⊆ separated G b ∧ Rich G p b := by
  let U := (colors p univ).filter (fun b => separated G a ⊆ separated G b)
  have hU : a ∈ U := mem_filter.mpr ⟨all_colors ha,Subset.rfl⟩
  obtain ⟨b,hb,hm⟩ := exists_max_image U (fun b => (separated G b).card) ⟨a,hU⟩
  obtain ⟨hc,hs⟩ := mem_filter.mp hb
  have hu := colors_mem hp hc
  refine ⟨b,hu,hs,?_⟩
  intro i hi
  by_contra! h
  obtain ⟨d,hd,he⟩ := improve hG hu hi h
  exact (card_lt_card he).not_ge (hm d (mem_filter.mpr ⟨all_colors hd,hs.trans he.1⟩))

end
end Frontier.Peel
