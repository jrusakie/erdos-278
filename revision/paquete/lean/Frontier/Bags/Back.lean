import Frontier.Bags.Complete

/-! Reconstruction reads the two numerical choices, transports
their labels to the requested parent representative, and descends. -/
namespace Frontier.Bags
open Finset Sieve
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c : I → ℕ} {S A B U V : Finset I}
variable {F K : Finset (Finset I)} {i j : I} {d r p q t h w : ℕ}
open Frontier.Bags.Tree
variable {T L R : Tree I} {G : Peel.Edges I}

def merge (S : Finset I) (L : Tree I) (b u v : I → ℕ) (i : I) :=
  if i ∈ S then b i else if i ∈ scope L then u i else v i

variable [Fintype I] {x : Item I}

abbrev Read (I : Type*) := Item I → (I → ℕ) → I → ℕ

def descend (n : I → ℕ) (r h : ℕ) (S : Finset I) (L : Tree I)
    (f : Read I) (a b : I → ℕ) :=
  let Z := S ∩ bag L
  let y := ask (Sieve.alphabet r h) Z a (grid n r h L)
  f y (repaint r h Z y.1 b)

def back (n : I → ℕ) (r h : ℕ) : Tree I → Read I
  | tip _ _, _, b => b
  | join S L R, x, b =>
    merge S L b (descend n r h S L (back n r h L) x.1 b)
      (descend n r h S R (back n r h R) x.1 b)

def Sound (n : I → ℕ) (r h : ℕ) (T : Tree I) :=
  ∀ x ∈ grid n r h T, ∀ b, Equal (Sieve.alphabet r h) (bag T) x.1 b →
    (∀ i ∈ bag T, back n r h T x b i = b i) ∧ sumOn n (back n r h T x b) (terms T) = x.2

theorem child (ht : Valid T) (hf : Fits n (Sieve.alphabet r h) (terms T))
    (hs : Sound n r h T) (ha : Equal (Sieve.alphabet r h) S a b) :
    let u := descend n r h S T (back n r h T) a b
    (∀ i ∈ S ∩ bag T, u i = b i) ∧
      sumOn n u (terms T) = (ask (Sieve.alphabet r h) (S ∩ bag T) a (grid n r h T)).2 := by
  let v := ask (Sieve.alphabet r h) (S ∩ bag T) a (grid n r h T)
  obtain ⟨hv,he,_⟩ := query (complete ht hf) (Equal.refl _ S a)
  have hh : Equal (Sieve.alphabet r h) (S ∩ bag T) v.1 b :=
    he.symm.trans (ha.restrict inter_subset_left)
  obtain ⟨hu,hg⟩ := hs v hv _ (repainted hh (bag T))
  exact ⟨fun i hi => (hu i (mem_inter.mp hi).2).trans (literal _ _ _ _ _ hi),hg⟩

theorem merged (ht : Valid (join S L R)) (n b u v : I → ℕ)
    (hu : ∀ i ∈ S ∩ bag L, u i = b i) (hv : ∀ i ∈ S ∩ bag R, v i = b i) :
    sumOn n (merge S L b u v) (terms (join S L R)) = sumOn n u (terms L) + sumOn n v (terms R) := by
  rw [cost_join ht]
  apply congrArg₂ (· + ·)
  · apply change ht.1
    intro i hi
    rw [merge]
    split
    next hs => exact (hu i (mem_inter.mpr ⟨hs,ht.2.2.2.2.1 (mem_inter.mpr ⟨hs,hi⟩)⟩)).symm
    rfl
  apply change ht.2.1
  intro i hi
  rw [merge]
  split
  next hs => exact (hv i (mem_inter.mpr ⟨hs,ht.2.2.2.2.2 (mem_inter.mpr ⟨hs,hi⟩)⟩)).symm
  next hs => rw [ite_eq_right (fun hl => hs (ht.2.2.2.1 (mem_inter.mpr ⟨hl,hi⟩)))]

end
end Frontier.Bags
