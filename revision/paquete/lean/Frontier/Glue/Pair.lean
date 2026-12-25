import Frontier.Glue.Separation

/-! The two-row hole count determines whether the high classes meet.
The period in use is the common period of the whole high family. -/
namespace Frontier.Glue
open Finset
open scoped Classical
noncomputable section

variable {V : Type*}
variable {r n : V → ℕ} {t : Finset V} {d : ℕ} {U : ℕ → Finset V} {C : ℕ → V → ℕ}
variable {i j : V} {c : V → ℕ}

def overlap (r : V → ℕ) (t : Finset V) (i j : V) (c : V → ℕ) :=
  ∑ z ∈ range (spanOf r t),
    if z % r i = c i % r i ∧ z % r j = c j % r j then 1 else 0

theorem pair_count (hr : ∀ i, 0 < r i) (hi : i ∈ t) (hj : j ∈ t) :
    Cut.gap r t {i,j} c + Cut.size r t i + Cut.size r t j =
    (∑ _ ∈ range (spanOf r t), (1 : ℕ)) + overlap r t i j c := by
  have he (k) (hk : k ∈ t) : Cut.size r t k =
      ∑ z ∈ range (spanOf r t), if z % r k = c k % r k then 1 else 0 :=
    (constant_project (dvd_lcm hk) (Nat.mod_lt (c k) (hr k))).symm
  rw [Cut.gap,card_filter,he i hi,he j hj,overlap]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  by_cases hu : z % r i = c i % r i <;> by_cases hv : z % r j = c j % r j <;>
    simp [avoids,hu,hv]

theorem overlap_pos (hr : ∀ i, 0 < r i) (hi : i ∈ t) (hj : j ∈ t) :
    0 < overlap r t i j c ↔ c i ≡ c j [MOD (r i).gcd (r j)] := by
  constructor
  · intro h
    by_contra hc
    have he : overlap r t i j c = 0 := by
      apply sum_eq_zero
      intro z _
      apply ite_eq_right
      rintro ⟨hu,hv⟩
      exact hc (((show z ≡ c i [MOD r i] from hu).symm.of_dvd (Nat.gcd_dvd_left _ _)).trans
        ((show z ≡ c j [MOD r j] from hv).of_dvd (Nat.gcd_dvd_right _ _)))
    omega
  · intro h
    obtain ⟨z,hu,hv⟩ := Nat.chineseRemainder' h
    let x := z % spanOf r t
    have hi' : x ≡ c i [MOD r i] := ((Nat.mod_modEq z _).of_dvd (dvd_lcm hi)).trans hu
    have hj' : x ≡ c j [MOD r j] := ((Nat.mod_modEq z _).of_dvd (dvd_lcm hj)).trans hv
    let F (z : ℕ) := if z % r i = c i % r i ∧ z % r j = c j % r j then 1 else 0
    have hp : 0 < F x := by unfold F; rw [ite_eq_left ⟨hi',hj'⟩]; exact Nat.zero_lt_one
    exact hp.trans_le (single_le_sum (f := F) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.mod_lt _ (span_pos hr _))))

theorem pair_visible (hr : ∀ i, 0 < r i) (hi : i ∈ t) (hj : j ∈ t) {a b : V → ℕ}
    (h : Cut.gap r t {i,j} a = Cut.gap r t {i,j} b) :
    a i ≡ a j [MOD (r i).gcd (r j)] ↔ b i ≡ b j [MOD (r i).gcd (r j)] := by
  have he := pair_count (c := a) hr hi hj
  rw [h,pair_count hr hi hj] at he
  rw [← overlap_pos hr hi hj,← overlap_pos hr hi hj,Nat.add_left_cancel he]

end
end Frontier.Glue
