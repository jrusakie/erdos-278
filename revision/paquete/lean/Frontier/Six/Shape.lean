import Frontier.Conflict.Queries

/-! One row too many for a common alphabet of size 2m. Require
only that every pair of different rows have this same gcd. -/
namespace Frontier.Six
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {m : ℕ} {n a b x y : I → ℕ}
variable {S T U V : Finset I} {i j u v : I} {B : Finset (Finset I)} {C : List (I → ℕ)}

structure Shape (m : ℕ) (n : I → ℕ) : Prop where
  positive : 0 < m
  size : Fintype.card I = 2*m+1
  pos : ∀ i, 0 < n i
  common : ∀ i j, i ≠ j → (n i).gcd (n j) = 2*m

def evenRows (x : I → ℕ) := univ.filter fun i => x i % 2 = 0

def major (m : ℕ) (x : I → ℕ) :=
  if m < (evenRows x).card then evenRows x else univ \ evenRows x

def side (S : Finset I) := fun i => if i ∈ S then 0 else (1 : ℕ)

theorem side_major (h : S.card = m+1) : major m (side S) = S := by
  have he : evenRows (side S) = S := by
    ext i
    rw [evenRows,mem_filter]
    by_cases hi : i ∈ S <;> simp [side,hi]
  rw [major,he,ite_eq_left (by omega)]

theorem big (h : Shape m n) (x : I → ℕ) : m < (major m x).card := by
  rw [major]
  split
  · assumption
  rw [card_sdiff_of_subset (subset_univ _),card_univ,h.size]
  omega

theorem same_side (m : ℕ) (x : I → ℕ) (i j : I) :
    x i ≡ x j [MOD 2] ↔ (i ∈ major m x ↔ j ∈ major m x) := by
  have hi := Nat.mod_lt (x i) (by decide : 0 < 2)
  have hj := Nat.mod_lt (x j) (by decide : 0 < 2)
  unfold major Nat.ModEq
  split <;> simp only [evenRows,mem_sdiff,mem_filter,mem_univ,true_and] <;> omega

theorem divides (h : Shape m n) (i : I) : 2*m ∣ n i := by
  have hp := h.positive
  obtain ⟨j,he⟩ := Fintype.exists_ne_of_one_lt_card (α:=I) (by rw [h.size]; omega) i
  rw [← h.common i j he.symm]
  exact Nat.gcd_dvd_left _ _

theorem fits (h : Shape m n) : Conflict.Fits n 2 x a ↔ ∀ i, a i ≡ x i [MOD 2] := by
  have hh (i : I) : (n i).gcd 2 = 2 :=
    Nat.gcd_eq_right ((dvd_mul_right _ _).trans (divides h i))
  simp only [Conflict.Fits,hh]

end
end Frontier.Six
