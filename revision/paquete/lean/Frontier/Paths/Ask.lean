import Frontier.Paths.Projection

/-! A genuinely conditional maximum, with the supplied labels
reproduced literally, even if they are not reduced. -/
namespace Frontier.Paths
open Finset Peel Conflict
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c x y : I → ℕ} {S T U V W : Finset I}
variable {E F H K : Edges I} {i j k u v : I} {d e f : ℕ}
open Bags Sieve
open Frontier.Bags.Tree
variable [Fintype I] {D : Bags.Tree I} {r h q : ℕ} {𝒞 : Finset (Finset I)}

def comparisons (𝒞 : Finset (Finset I)) := 𝒞.biUnion Finset.offDiag

omit [Fintype I] in
theorem relevant (hf : Fits n q 𝒞) : Covers n (comparisons 𝒞) (fun _ => q) := by
  intro i j he
  rcases he with he|he
  · obtain ⟨U,hu,hh⟩ := mem_biUnion.mp he
    obtain ⟨hi,hj,he⟩ := mem_offDiag.mp hh
    exact hf _ hu _ hi _ hj he
  obtain ⟨U,hu,hh⟩ := mem_biUnion.mp he
  obtain ⟨hj,hi,he⟩ := mem_offDiag.mp hh
  exact hf _ hu _ hi _ hj he.symm

theorem price_eq (he : outcome n (comparisons 𝒞) a = outcome n (comparisons 𝒞) b) :
    sumOn n a 𝒞 = sumOn n b 𝒞 := by
  apply sum_congr rfl
  intro U hu
  have ht : U.offDiag ⊆ comparisons 𝒞 := fun _ h => mem_biUnion.mpr ⟨_,hu,h⟩
  have hh (c : I → ℕ) :
      U.offDiag ⊆ outcome n (comparisons 𝒞) c ↔ U.offDiag ⊆ graph n c :=
    ⟨fun h => h.trans inter_subset_right, fun h => subset_inter ht h⟩
  simp only [part,Compact.term,present,← hh,he]

def price (n : I → ℕ) (r h : ℕ) (D : Bags.Tree I) (S : Finset I) (a : I → ℕ) :=
  (ask (Sieve.alphabet r h) S a (Bags.grid n r h D)).2

def realize (n : I → ℕ) (r h : ℕ) (D : Bags.Tree I) (S : Finset I) (a : I → ℕ) :=
  descend n r h S D (back n r h D) a a

theorem constrained (ht : Valid D) (hf : Fits n (Sieve.alphabet r h) (terms D)) (hs : S ⊆ bag D)
    (a : I → ℕ) :
    Fixed S a (realize n r h D S a) ∧
    sumOn n (realize n r h D S a) (terms D) = price n r h D S a ∧
    ∀ x, Fixed S a x → sumOn n x (terms D) ≤ price n r h D S a := by
  obtain ⟨hh,hv⟩ := child ht hf (Bags.sound ht hf) (Equal.refl _ S a)
  have he := inter_eq_left.mpr hs
  rw [he] at hh hv
  refine ⟨hh,hv,?_⟩
  intro x hx
  have hu := (Bags.query (Bags.complete ht hf) (Equal.of_eq hx (Sieve.alphabet r h))).2.2
  rw [he] at hu
  exact hu

theorem price_le (hn : ∀ i, 0 < n i) (ht : Valid D) (hf : Fits n (Sieve.alphabet r h) (terms D))
    (hs : S ⊆ bag D) (hh : Test n (comparisons (terms D)) S a b) :
    price n r h D S a ≤ price n r h D S b := by
  obtain ⟨ha,he,_⟩ := constrained ht hf hs a
  obtain ⟨y,hy,hg⟩ := hh.swap hn ha
  rw [← he,← price_eq hg]
  exact (constrained ht hf hs b).2.2 y hy

theorem interchangeable (hn : ∀ i, 0 < n i) (ht : Valid D) (hf : Fits n (Sieve.alphabet r h) (terms D))
    (hs : S ⊆ bag D) (hh : key n (comparisons (terms D)) S a = key n (comparisons (terms D)) S b) :
    price n r h D S a = price n r h D S b ∧
    Fixed S b (realize n r h D S b) ∧
    sumOn n (realize n r h D S b) (terms D) = price n r h D S a := by
  have hp := equal_key.mp hh
  have he := le_antisymm (price_le hn ht hf hs hp) (price_le hn ht hf hs hp.symm)
  obtain ⟨hb,hv,_⟩ := constrained ht hf hs b
  exact ⟨he,hb,hv.trans he.symm⟩

end
end Frontier.Paths
