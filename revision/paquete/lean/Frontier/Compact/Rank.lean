import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A triangular array of conflicts gives a product bound. No numerical
linear algebra, interpolation or search for a basis is needed. -/
namespace Frontier.Compact
open Finset Matrix
open scoped Classical
noncomputable section

variable {B J K : Type*} [Fintype B] [LinearOrder K]

theorem triangle (D : Finset J) (key : B → K) (hk : Function.Injective key)
    (L R : B → J → ℤ)
    (diag : ∀ b, ∀ e ∈ D, L b e ≠ R b e)
    (off : ∀ b t, key t < key b → ∃ e ∈ D, L b e = R t e) :
    Fintype.card B ≤ 2^D.card := by
  let M : Matrix B B ℤ := Matrix.of fun b t => ∏ e ∈ D, (L b e - R t e)
  let A : Matrix B (↥D.powerset) ℤ :=
    Matrix.of fun b s => ∏ e ∈ s.val, L b e
  let C : Matrix (↥D.powerset) B ℤ :=
    Matrix.of fun s t => ∏ e ∈ D \ s.val, - R t e
  have he : M = A * C := by
    ext b t
    rw [Matrix.mul_apply]
    change (∏ e ∈ D, (L b e - R t e)) =
      ∑ s : ↥D.powerset, (∏ e ∈ s.val, L b e) * ∏ e ∈ D \ s.val, -R t e
    simp only [sub_eq_add_neg,Finset.prod_add]
    exact (sum_attach D.powerset (fun s => (∏ e ∈ s, L b e) * ∏ e ∈ D \ s, -R t e)).symm
  let : LinearOrder B := LinearOrder.lift' key hk
  have ht : M.IsUpperTriangular := by
    intro b t h
    obtain ⟨e,he,hb⟩ := off b t h
    exact prod_eq_zero he (sub_eq_zero.mpr hb)
  have hn : M.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular ht]
    exact prod_ne_zero_iff.mpr fun b _ => prod_ne_zero_iff.mpr fun e h =>
      sub_ne_zero.mpr (diag b e h)
  rw [← Matrix.rank_of_det_ne_zero hn,he]
  refine (rank_mul_le_left A C).trans ((rank_le_card_width A).trans_eq ?_)
  rw [Fintype.card_coe,card_powerset]

end
end Frontier.Compact
