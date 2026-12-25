import Frontier.Balance.Chart

/-! The reference vector has widely separated subset sums. -/
namespace Frontier.Balance
open Finset
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] {C : Chart J} {S : ℝ} {r : J → ℝ} {f g : J → J}

def encode (C : Chart J) (f : J → J) (i : J) : ℕ :=
  ∑ j ∈ univ.filter (fun j => f j = i), C.c j

theorem Chart.inject (C : Chart J) (h : ∀ i, encode C f i = encode C g i) : f = g := by
  funext i
  have he := C.digit (fun j => if f j = f i then 1 else 0)
    (fun j => if g j = f i then 1 else 0) (fun _ => by split <;> decide)
    (fun _ => by split <;> decide) (by simpa only [encode,sum_filter,mul_ite,mul_one,mul_zero] using h (f i))
  have hi := congrFun he i
  by_contra hn
  simp [Ne.symm hn] at hi

theorem Shape.interval (hr : Shape C S r) (hs : 0 < S) (f : J → J) (i : J) :
    4*encode C f i*S ≤ pack f r i ∧ pack f r i ≤ 4*encode C f i*S + S := by
  let s := univ.filter (fun j => f j = i)
  have he : 4*(encode C f i : ℝ)*S = ∑ j ∈ s, 4*(C.c j : ℝ)*S := by
    simp [encode,s,mul_sum, sum_mul]
  rw [he]
  refine ⟨sum_le_sum fun j _ => (hr j).1,?_⟩
  have hh : (s.card : ℝ) ≤ Fintype.card J := by exact_mod_cast card_le_univ s
  have he' := (mul_le_mul_of_nonneg_right hh C.small.le).trans C.error
  apply (sum_le_sum (s := s) (fun j _ => (hr j).2)).trans
  simp only [add_mul,sum_add_distrib,sum_const,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_right he' hs.le]

theorem Shape.frame (hr : Shape C S r) (hs : 0 < S) : Frame C.K S r := by
  refine ⟨hs,?_,?_⟩
  · intro f i
    have hh (j) : 0 ≤ r j := by linarith [hr.lower hs j]
    rw [pack,abs_of_nonneg (sum_nonneg fun j _ => hh j)]
    apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => hh i).trans
    linarith [hr.cap hs,mul_le_mul_of_nonneg_right C.level hs.le]
  intro f g h
  apply C.inject
  have aux (a b : J → J) (i : J) (hi : pack a r i - pack b r i ≤ S) :
      encode C a i ≤ encode C b i := by
    by_contra! hh
    have hn : (encode C b i : ℝ) + 1 ≤ encode C a i := by exact_mod_cast hh
    linarith [(hr.interval hs a i).1,(hr.interval hs b i).2,mul_le_mul_of_nonneg_right hn hs.le]
  intro i
  exact le_antisymm (aux f g i (abs_le.mp (h i)).2) (aux g f i (by linarith [(abs_le.mp (h i)).1]))

end
end Frontier.Balance
