import Frontier.Balance.Descent

/-! Binary coordinates with a small tolerance separate every grouping. -/
namespace Frontier.Balance
open Finset
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] {K S T μ : ℝ} {r t z y : J → ℝ} {f g : J → J}

structure Chart (J : Type) [Fintype J] where
  c : J → ℕ
  ε : ℝ
  M : ℝ
  K : ℝ
  μ : ℝ
  positive : ∀ i, 0 < c i
  digit : ∀ f g : J → ℕ, (∀ j, f j ≤ 1) → (∀ j, g j ≤ 1) →
    (∑ j, c j * f j) = ∑ j, c j * g j → f = g
  small : 0 < ε
  short : ε ≤ 1
  error : Fintype.card J * ε ≤ 1
  cap : (∑ i, (4*(c i : ℝ) + ε)) ≤ M
  base : 1 ≤ M
  budget : 4*(Fintype.card J+1 : ℝ)*M ≤ K
  ratio : Ratio K μ

theorem chart (J : Type) [Fintype J] : Nonempty (Chart J) := by
  obtain ⟨c,hc⟩ := Menu.radix (univ : Finset J) 1
  have hp (i : J) : 0 < c i := by
    by_contra! h
    have hc' := hc (fun j => if j = i then 1 else 0) (fun _ => 0)
      (fun j => by split <;> decide) (fun _ => by decide)
    have he := hc' (by simp [mul_ite,Nat.eq_zero_of_le_zero h]) i (mem_univ i)
    simp at he
  let d : ℝ := Fintype.card J
  let ε := 1/(d+1)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have he : 0 < ε := by unfold ε; positivity
  let M := (∑ i, (4*(c i : ℝ) + ε)) + 1
  have hm : 1 ≤ M := by unfold M; exact le_add_of_nonneg_left (sum_nonneg fun _ _ => by positivity)
  let K := 4*(d+1)*M
  have hk : 1 ≤ K := by
    unfold K
    nlinarith
  let μ := 1/(4*K)
  have hμ : 0 < μ := div_pos (by norm_num) (by linarith)
  refine ⟨⟨c,ε,M,K,μ,hp,fun f g hf hg eq => funext fun i => hc f g hf hg eq i (mem_univ _),
    he,?_,?_,le_add_of_nonneg_right (by norm_num),hm,le_rfl,⟨hμ,?_,hk,?_⟩⟩⟩
  · exact div_le_one_of_le₀ (by linarith) (by linarith)
  · change d*(1/(d+1)) ≤ 1
    rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < d+1)]
    linarith
  · rw [show μ = 1/(4*K) from rfl,div_le_iff₀ (by linarith : 0 < 4*K)]
    linarith
  · rw [show μ = 1/(4*K) from rfl,mul_one_div,div_self (by linarith : 4*K ≠ 0)]

variable {C : Chart J}

def Shape (C : Chart J) (S : ℝ) (r : J → ℝ) :=
  ∀ i, 4*C.c i*S ≤ r i ∧ r i ≤ (4*C.c i+C.ε)*S

theorem Chart.level (C : Chart J) : 4*C.M ≤ C.K := by
  have hd : 0 ≤ (Fintype.card J : ℝ) := Nat.cast_nonneg _
  nlinarith [C.budget,C.base]

theorem Shape.lower (hr : Shape C S r) (hs : 0 < S) (i : J) : 4*S ≤ r i := by
  have hh : (1:ℝ) ≤ C.c i := by exact_mod_cast C.positive i
  nlinarith [(hr i).1]

theorem Shape.cap (hr : Shape C S r) (hs : 0 < S) : ∑ i, r i ≤ C.M*S := by
  apply (sum_le_sum (s := univ) (fun i _ => (hr i).2)).trans
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right C.cap hs.le

theorem Shape.bound (hr : Shape C S r) (hs : 0 < S) (i : J) : r i ≤ C.M*S :=
  (single_le_sum (f := r) (fun j _ => by linarith [hr.lower hs j]) (mem_univ i)).trans (hr.cap hs)

end
end Frontier.Balance
