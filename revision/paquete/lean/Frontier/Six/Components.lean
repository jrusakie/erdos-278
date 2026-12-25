import Frontier.Six.Label

/-! The prefix graph is exactly the disjoint union of two cliques.
The smaller clique is irrelevant after suffix optimization. -/
namespace Frontier.Six
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {m : ℕ} {n a b x y : I → ℕ}
variable {S T U V : Finset I} {i j u v : I} {B : Finset (Finset I)} {C : List (I → ℕ)}
open Conflict

theorem residue (h : Shape m n) (he : i ≠ j) :
    (rest n 2 i).gcd (rest n 2 j) = m := by
  unfold rest
  rw [← Peel.residual_pair (h.pos i) (h.pos j) (by decide : 0 < 2),h.common i j he,
    Nat.gcd_eq_right (dvd_mul_right _ _),Nat.mul_div_cancel_left _ (by decide)]

theorem in_state (h : Shape m n) : (i,j) ∈ state n 2 x ↔
    i ≠ j ∧ (i ∈ major m x ↔ j ∈ major m x) := by
  rw [state,Peel.mem_remain,mem_offDiag]
  simp only [mem_univ,true_and]
  by_cases he : i = j
  · simp [he]
  rw [h.common i j he,Nat.gcd_eq_right (dvd_mul_right _ _),same_side m]

theorem minor (h : Shape m n) (x : I → ℕ) :
    (univ \ major m x).card ≤ m := by
  rw [card_sdiff_of_subset (subset_univ _),card_univ,h.size]
  have := big h x
  omega

theorem upper_key (h : Shape m n) (x : I → ℕ) :
    key n 2 x ⊆ (major m x).offDiag := by
  rw [key_eq h.pos,← Conflict.order]
  intro a
  let b := fun i => if i ∈ major m x then a i else number (univ \ major m x) i
  refine ⟨b,?_⟩
  rintro ⟨i,j⟩ he
  obtain ⟨hs,hg⟩ := mem_outcome.mp he
  obtain ⟨hij,hm⟩ := (in_state h).mp hs
  rw [Peel.mem_graph] at hg
  by_cases hi : i ∈ major m x
  · have hj := hm.mp hi
    unfold b at hg
    rw [ite_eq_left hi,ite_eq_left hj] at hg
    exact mem_outcome.mpr ⟨mem_offDiag.mpr ⟨hi,hj,hij⟩,(Peel.mem_graph _ _ _ _).mpr hg⟩
  have hj := hm.not.mp hi
  have h₁ : i ∈ univ \ major m x := mem_sdiff.mpr ⟨mem_univ _,hi⟩
  have h₂ : j ∈ univ \ major m x := mem_sdiff.mpr ⟨mem_univ _,hj⟩
  unfold b at hg
  rw [ite_eq_right hi,ite_eq_right hj,residue h hij] at hg
  exact False.elim (hij (number_inj h₁ h₂ (hg.eq_of_lt_of_lt
    ((number_lt h₁).trans_le (minor h x)) ((number_lt h₂).trans_le (minor h x)))))

end
end Frontier.Six
