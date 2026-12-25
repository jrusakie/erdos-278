import Frontier.Sieve.Thin

/-! A common period for the surviving comparisons. Its prime
exponents are quadratic in the bit length of the row count. -/
namespace Frontier.Sieve
open Finset Peel
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {n a b : I → ℕ} {G H : Edges I}
variable {i j u v : I} {d p k r s w h : ℕ} {x : I × ℕ}

def depthBound (r w : ℕ) := 4*w*(bits r)^2

def ceiling (r w : ℕ) := alphabet (2*w) (depthBound r w)

theorem decay (hn : ∀ i, 0 < n i) (hr : Fintype.card I ≤ r)
    (hs : Stable n (moves I r (height n)) G) (hG : Simple G) (hw : Thin G w)
    (hp : p.Prime) (k : ℕ) :
    2^k * (users n G p (4*w*bits r*k)).card ≤ r := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul]
    exact (card_le_univ _).trans hr
  | succ k ih =>
    rw [pow_succ,mul_assoc,Nat.mul_succ]
    exact (Nat.mul_le_mul_left _ (half hn hr hs hG hw hp _)).trans ih

theorem height_le (hn : ∀ i, 0 < n i) (hr : Fintype.card I ≤ r)
    (hs : Stable n (moves I r (height n)) G) (hG : Simple G) (hw : Thin G w)
    (hp : p.Prime) (he : (i,j) ∈ G) :
    (edge n i j).factorization p ≤ depthBound r w := by
  by_contra ht
  have hi : i ∈ users n G p (depthBound r w) :=
    user.mpr ⟨j,mem_high.mpr ⟨he,lt_of_not_ge ht⟩⟩
  have hh := Nat.mul_le_mul_left (2^bits r) (show 1 ≤ (users n G p (depthBound r w)).card from
    card_pos.mpr ⟨_,hi⟩)
  rw [mul_one,depthBound,pow_two,← mul_assoc] at hh
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) r).not_ge
    (hh.trans (decay hn hr hs hG hw hp (bits r)))

theorem bounded (hn : ∀ i, 0 < n i) (hr : Fintype.card I ≤ r)
    (hs : Stable n (moves I r (height n)) G) (hG : Simple G) (hw : Thin G w)
    (he : (i,j) ∈ G) :
    edge n i j ∣ ceiling r w := by
  apply fits (edge_pos hn i j)
  intro p hp hg
  have hu : i ∈ users n G p 0 :=
    user.mpr ⟨j,mem_high.mpr ⟨he,hp.factorization_pos_of_dvd (edge_pos hn i j).ne' hg⟩⟩
  exact ⟨prime_le hn hr hs hG hw hp hu,height_le hn hr hs hG hw hp he⟩

end
end Frontier.Sieve
