import Frontier.Alternative.Cone

/-! Convex domination of a bounded integral column has a certificate
consisting of a nonempty multiset of columns. -/
namespace Frontier.Alternative
open Finset
open scoped Classical
noncomputable section
open Separation
variable {I J : Type*} [Fintype I] [Fintype J] {M : I → J → ℕ} {f : J → ℕ}

def Mix (M : I → J → ℕ) (f : J → ℕ) (r : I → ℕ) :=
  0 < ∑ i, r i ∧ ∀ j, (∑ i, r i*M i j) ≤ (∑ i, r i)*f j

theorem mix (h : ∀ w, ∃ i, dot w (M i) ≤ dot w f) : ∃ r, Mix M f r := by
  let D := fun i j => (M i j : ℤ)-f j
  have hh (w : J → ℕ) : ∃ i, test univ w (D i) ≤ 0 := by
    obtain ⟨i,hi⟩ := h w
    refine ⟨i,?_⟩
    simp only [test,D,mul_sub,sum_sub_distrib,sub_nonpos]
    unfold dot at hi
    exact_mod_cast hi
  obtain ⟨r,hr,hg⟩ := integral D hh
  refine ⟨r,hr,?_⟩
  intro j
  have he := hg j
  simp only [D,mul_sub,sum_sub_distrib,sub_nonpos,← sum_mul] at he
  exact_mod_cast he

def price (p : J → ℝ) (v : J → ℕ) := ∑ j, p j*(v j : ℝ)

theorem bound {r : I → ℕ} (hm : Mix M f r) (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) :
    (∑ i, (r i : ℝ)*price p (M i)) ≤ (∑ i, (r i : ℝ))*price p f := by
  unfold price
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  have hx : (∑ i, (r i : ℝ)*M i j) ≤ (∑ i, (r i : ℝ))*f j := by exact_mod_cast hm.2 j
  rw [mul_left_comm (∑ i, (r i : ℝ)) (p j)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hx (hp j))
  rw [mul_sum]
  exact sum_le_sum (fun i _ => (mul_left_comm _ _ _).le)

theorem witness {r : I → ℕ} (hm : Mix M f r) (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) :
    ∃ i, price p (M i) ≤ price p f := by
  have ht := bound hm p hp
  rw [sum_mul] at ht
  by_contra! h
  obtain ⟨i,_,hi⟩ := (sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hm.1
  apply ht.not_gt
  exact sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (h j).le (Nat.cast_nonneg _))
    ⟨i,mem_univ i,mul_lt_mul_of_pos_left (h i) (by exact_mod_cast hi)⟩

theorem price_nat (w f : J → ℕ) : price (fun i => (w i : ℝ)) f = dot w f := by
  simp [price,dot]

theorem iff_mix : (∀ w, ∃ i, dot w (M i) ≤ dot w f) ↔ ∃ r, Mix M f r := by
  refine ⟨mix,?_⟩
  rintro ⟨r,h⟩ w
  obtain ⟨i,hi⟩ := witness h (fun j => w j) (fun _ => Nat.cast_nonneg _)
  rw [price_nat,price_nat] at hi
  exact ⟨i,by exact_mod_cast hi⟩

end
end Frontier.Alternative
