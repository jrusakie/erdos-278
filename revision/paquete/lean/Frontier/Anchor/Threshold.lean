import Frontier.Anchor.Prices

/-! No ties in the single-row comparisons. An improvement is both
necessary and sufficient to disprove this proposed optimum. -/
namespace Frontier.Anchor
open Finset Orbit
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
theorem unequal (h : Private n s d) (hj : j ∈ s) (hB : B ⊆ s) (ho : j ∉ B) :
    (rest n d j - 1) * plain (rest n d) B ≠ rest n d j * marked (rest n d) B := by
  intro he
  let r := rest n d
  have hc : Nat.Coprime (r j) (plain r B) := Nat.Coprime.prod_right fun k hk =>
    h.sep j hj k (hB hk) (fun ht => ho (ht.symm ▸ hk))
  have hd : r j ∣ r j-1 := hc.dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right _ _)
  have hh : 1 < r j := h.large j hj
  exact (not_le_of_gt (show r j-1 < r j by omega)) (Nat.le_of_dvd (by omega) hd)

theorem one_move (h : Single n s d A) (hi : i ∈ s \ A) (hj : j ∈ A) :
    (clear n s (number A)).card < (clear n s (change A i j)).card ↔
      Strong (rest n d) ((s \ A).erase i) j := by
  have he := exchange h (mem_sdiff.mp hi).1 j
  obtain ⟨hl,hr⟩ := prices h hi hj
  rw [hl,hr] at he
  have hp : 0 < plain (rest n d) (A.erase j) :=
    prod_pos fun k hk => Nat.zero_lt_of_lt (h.privatePart.large k (h.subset (mem_erase.mp hk).2))
  have hw : (clear n s (number A)).card < (clear n s (change A i j)).card ↔
      plain (rest n d) (A.erase j) * ((rest n d j-1) * plain (rest n d) ((s \ A).erase i)) <
      plain (rest n d) (A.erase j) * (rest n d j * marked (rest n d) ((s \ A).erase i)) := by
    omega
  rw [hw,mul_lt_mul_iff_right₀ hp]
  rfl

theorem failure (h : Single n s d A) (hi : i ∈ s \ A) (hj : j ∈ A)
    (hx : ¬Strong (rest n d) ((s \ A).erase i) j) :
    (clear n s (change A i j)).card < (clear n s (number A)).card := by
  have hn := unequal h.privatePart (h.subset hj)
    (show (s \ A).erase i ⊆ s from (erase_subset _ _).trans sdiff_subset)
    (fun h => (mem_sdiff.mp (mem_erase.mp h).2).2 hj)
  have he := exchange h (mem_sdiff.mp hi).1 j
  obtain ⟨hl,hr⟩ := prices h hi hj
  rw [hl,hr] at he
  have hp : 0 < plain (rest n d) (A.erase j) :=
    prod_pos fun k hk => Nat.zero_lt_of_lt (h.privatePart.large k (h.subset (mem_erase.mp hk).2))
  have hh := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne (le_of_not_gt hx) hn.symm) hp
  unfold marked plain at he hh
  omega

theorem threshold (h : Single n s d A) :
    Optimal n s (number A) ↔ Criterion n s d A := by
  refine ⟨?_,sufficient h⟩
  intro ha j hj i hi
  by_contra ht
  exact (failure h hi hj ht).not_ge (ha _)

end
end Frontier.Anchor
