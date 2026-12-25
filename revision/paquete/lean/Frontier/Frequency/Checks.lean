import Frontier.Frequency.Family

/-! A homogeneous, integer-verifiable system for finding laws. The
positive scale is common to all anchors and all response mixtures. -/
namespace Frontier.Frequency
open Finset Menu Rays Tariff Separation
open scoped Classical
noncomputable section
variable {d e f p q D : ℕ} {u v z : Vector} {L R S : Finset Vector}
variable {I : Type*} {n a b : I → ℕ} {s t : Finset I}
abbrev Matrix (e : ℕ) (L : Finset Vector) := Bid e L → Bid e L → ℕ

def Checks (A : Data e L) (r : Matrix e L) :=
  0 < A.1 ∧
  (∀ i : ↥L, ∀ j : Fin e, view (A.2 i) Prod.snd j.val = A.1 * i.val j.val) ∧
  (∀ i, (∑ j, r i j) = A.1) ∧
  ∀ i t, (∑ j, r i j * bank e L j t) ≤ column e (view (A.2 i.1) i.2.val) Prod.snd t

theorem valid (he : 0 < e) (hL : ∀ u ∈ L, Relax.Trim e u)
    {A : Data e L} {r : Matrix e L} (h : Checks A r) : Valid A := by
  refine ⟨h.1,?_,?_⟩
  · intro i
    funext j
    by_cases hj : j < e
    · exact h.2.1 i ⟨j,hj⟩
    rw [trimmed _ _ j hj,scale,hL _ i.property j hj,mul_zero]
  intro u hu
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  let M := fun j : Bid e L => column e (scale A.1 j.1.val) j.2.val
  have hm : Alternative.Mix M (column e (view (A.2 i.1) i.2.val) Prod.snd) (r i) := by
    refine ⟨by rw [h.2.2.1]; exact h.1,fun t => ?_⟩
    rw [h.2.2.1]
    refine le_trans ?_ (Nat.mul_le_mul_left A.1 (h.2.2.2 i t))
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have hj : M j t = A.1 * bank e L j t := hz (cost e j.2.val t.val) _ j.1.val
    rw [hj,mul_left_comm]
  apply (weighted he).mpr
  intro w
  obtain ⟨j,hj⟩ := Alternative.iff_mix.mpr ⟨_,hm⟩ w
  exact ⟨_,⟨_,j.1.property,rfl⟩,_,hj⟩

theorem normal (hn : ∀ i, 0 < n i) (hd : e ∣ spanOf n s)
    (hl : Basis e (universeOf n s e) L) :
    ∃ (w : ↥L → Law e) (r : Matrix e L),
      (∀ i, view (w i) Prod.snd = i.val) ∧
      ∀ i, Alternative.Mix (bank e L) (column e (view (w i.1) i.2.val) Prod.snd) (r i) := by
  have he := Nat.pos_of_dvd_of_pos hd (span_pos hn _)
  choose w hw hw' using fun i : ↥L => exists_law hn hd (hl.1 i.property)
  choose r hr using fun i : Bid e L =>
    (Tariff.certificate he).mp (hl.2.1 _ (hw' i.1 i.2.val))
  exact ⟨w,r,hw,hr⟩

end
end Frontier.Frequency
