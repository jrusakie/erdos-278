import Frontier.Scale.Factors
import Frontier.Abundant.Together

/-! All numerical parameters are obtained from the row count.
The construction produces distinct squarefree moduli. -/
namespace Frontier.Scale
open Finset
open scoped Classical
noncomputable section
variable {k t m r : ℕ} {D : Finset ℕ}
open Anchor Abundant Orbit
variable {p : Rows D m → ℕ}
structure Design (r k : ℕ) (D : Finset ℕ) (m : ℕ) (p : Rows D m → ℕ) : Prop where
  scale : Bracket r k
  base : Pool k D
  total : short D + m = r
  parts : Factors k D m p

theorem construct (hr : 16777216 ≤ r) : ∃ k D m p, Design r k D m p := by
  obtain ⟨k,hk⟩ := bracket hr
  obtain ⟨D,hD⟩ := pool hk.start
  have hh : short D + (r - short D) = r := Nat.add_sub_of_le
    (hD.cost.trans ((show budget k ≤ 2*budget k by omega).trans hk.lower))
  obtain ⟨p,hp⟩ := factors hk hh
  exact ⟨k,D,r-short D,p,hk,hD,hh,hp⟩

def moduli (p : Rows D m → ℕ) (i : Rows D m) := shared D m i * p i

namespace Design
variable (h : Design r k D m p)
include h

theorem card : Fintype.card (Rows D m) = r := (size _ _).trans h.total

theorem half : r ≤ 2 * m := by
  have := h.scale.lower
  have := h.base.cost
  have := h.total
  omega

theorem positive : 0 < m := by
  have := h.half
  have := h.scale.lower
  have := h.scale.start
  have := index_le k
  omega

theorem common (i : Rows D m) : (p i).Coprime (period D) :=
  h.base.coprime h.scale.start (h.parts.prime i) (h.parts.lower i)

theorem low (i : Rows D m) : Anchor.low (moduli p) (period D) i = shared D m i := by
  rw [Anchor.low,moduli,(h.common i).gcd_mul_right_cancel,Nat.gcd_eq_left (shared_dvd i)]

theorem high (i : Rows D m) : rest (moduli p) (period D) i = p i := by
  have he := h.low i
  unfold Anchor.low at he
  rw [rest,he,moduli,Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos (shared_dvd i) h.base.positive)]

theorem inj : Function.Injective (moduli p) := by
  intro i j he
  apply h.parts.unique
  rw [← h.high i,← h.high j,rest,rest,he]

theorem free (i : Rows D m) : Squarefree (moduli p i) := by
  have hc := (h.common i).symm.of_dvd_left (shared_dvd i)
  exact (Nat.squarefree_mul hc).mpr ⟨(squarefree h.base.prime).squarefree_of_dvd
    (shared_dvd i),(h.parts.prime i).squarefree⟩

end Design

end
end Frontier.Scale
