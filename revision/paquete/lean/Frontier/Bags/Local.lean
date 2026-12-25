import Frontier.Bags.Table

/-! All numerical summands are local functions of a pattern, once
the shared divisors on the contributing pairs divide the alphabet. -/
namespace Frontier.Bags
open Finset Sieve
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c : I → ℕ} {S A B U V : Finset I}
variable {F K : Finset (Finset I)} {i j : I} {d r p q t h w : ℕ}
open Frontier.Bags.Tree
variable {T L R : Tree I} {G : Peel.Edges I}

def Fits (n : I → ℕ) (q : ℕ) (F : Finset (Finset I)) :=
  ∀ U ∈ F, ∀ i ∈ U, ∀ j ∈ U, i ≠ j → edge n i j ∣ q

theorem Fits.restrict (hh : Fits n q F) (hk : K ⊆ F) : Fits n q K :=
  fun _ hu => hh _ (hk hu)

variable [Fintype I]

theorem enough (hn : ∀ i, 0 < n i) (ht : Valid T) (he : terms T = cells (net n)) :
    Fits n (ceiling (Fintype.card I) (width T)) (terms T) :=
  fun _ hu _ hi _ hj hh => divisors hn ht he.symm.subset
    ((mem_cells.mp (he.subset hu)).2 (mem_offDiag.mpr ⟨hi,hj,hh⟩))

theorem same_cost (hf : Fits n q F) (hs : ∀ U ∈ F, U ⊆ S) (he : Equal q S a b) :
    sumOn n a F = sumOn n b F := by
  apply sum_congr rfl
  intro U hu
  have hh (i : I) (hi : i ∈ U) (j : I) (hj : j ∈ U) :
      a i ≡ a j [MOD (n i).gcd (n j)] ↔ b i ≡ b j [MOD (n i).gcd (n j)] := by
    by_cases h : i = j
    · subst j; exact iff_of_true (Nat.ModEq.refl _) (Nat.ModEq.refl _)
    have hd := hf U hu _ hi _ hj h
    exact he _ (hs _ hu hi) _ (hs _ hu hj) _ hd hd
  have h₀ : (∀ i ∈ U, ∀ j ∈ U, a i ≡ a j [MOD (n i).gcd (n j)]) ↔
      (∀ i ∈ U, ∀ j ∈ U, b i ≡ b j [MOD (n i).gcd (n j)]) :=
    ⟨fun h i hi j hj => (hh _ hi _ hj).mp (h i hi j hj),
      fun h i hi j hj => (hh _ hi _ hj).mpr (h i hi j hj)⟩
  unfold part Compact.term
  split
  next h => rw [ite_eq_left (h₀.mp h)]
  next h => rw [ite_eq_right (h₀.not.mp h)]

theorem change (ht : Valid T) (he : ∀ i ∈ scope T, a i = b i) (n : I → ℕ) :
    sumOn n a (terms T) = sumOn n b (terms T) := by
  apply sum_congr rfl
  intro U hu
  have hh (i : I) (hi : i ∈ U) := he i (lives ht hu hi)
  have h₀ : (∀ i ∈ U, ∀ j ∈ U, a i ≡ a j [MOD (n i).gcd (n j)]) ↔
      (∀ i ∈ U, ∀ j ∈ U, b i ≡ b j [MOD (n i).gcd (n j)]) := by
    constructor
    · intro h i hi j hj; rw [← hh i hi,← hh j hj]; exact h i hi j hj
    intro h i hi j hj; rw [hh i hi,hh j hj]; exact h i hi j hj
  unfold part Compact.term
  split
  next h => rw [ite_eq_left (h₀.mp h)]
  next h => rw [ite_eq_right (h₀.not.mp h)]

theorem cost_join (ht : Valid (join S L R)) (n a : I → ℕ) :
    sumOn n a (terms (join S L R)) = sumOn n a (terms L) + sumOn n a (terms R) :=
  sum_union ht.2.2.1

end
end Frontier.Bags
