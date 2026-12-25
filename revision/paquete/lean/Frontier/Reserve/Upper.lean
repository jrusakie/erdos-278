import Frontier.Reserve.Lower

/-! A short interval cannot contain most of the available mass.
Use a logarithmic binomial coefficient bound. -/
namespace Frontier.Reserve
open Finset Real
open scoped Classical
noncomputable section
open Forcing
open ArithmeticFunction hiding log id

theorem binomial {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s : Finset ℕ)
    (h : ∀ p ∈ s, p.Prime ∧ a < p ∧ b < p ∧ (p:ℝ) ≤ a+b) :
    mass s ≤ G (a+b) - G a - G b := by
  let N := ⌊a+b⌋₊
  let f (i : ℕ) := ((↑(N/i : ℕ) : ℝ) - ↑(⌊a⌋₊/i : ℕ) - ↑(⌊b⌋₊/i : ℕ))*Λ i
  have he : G (a+b) - G a - G b = ∑ i ∈ Ioc 0 N, f i := by
    unfold G
    rw [log_lattice (le_refl N),log_lattice (Nat.floor_mono (le_add_of_nonneg_right hb : a ≤ a+b)),
      log_lattice (Nat.floor_mono (le_add_of_nonneg_left ha : b ≤ a+b)),
      ← sum_sub_distrib,← sum_sub_distrib]
    simp only [f,sub_mul]
  have hi : s ⊆ Ioc 0 N := fun i hi => mem_Ioc.mpr ⟨(h i hi).1.pos,Nat.le_floor (h i hi).2.2.2⟩
  have hd : ⌊a⌋₊ + ⌊b⌋₊ ≤ N := Nat.le_floor (by rw [Nat.cast_add]; exact add_le_add (Nat.floor_le ha) (Nat.floor_le hb))
  have hp (i : ℕ) : 0 ≤ f i := by
    have hh : ⌊a⌋₊/i + ⌊b⌋₊/i ≤ N/i := Nat.div_add_div_le_add_div.trans (Nat.div_le_div_right hd)
    have hg : (↑(⌊a⌋₊/i : ℕ) : ℝ) + ↑(⌊b⌋₊/i : ℕ) ≤ ↑(N/i : ℕ) := by exact_mod_cast hh
    exact mul_nonneg (by linarith) (by simp)
  rw [he]
  refine le_trans (b := ∑ i ∈ s, f i) ?_ (sum_le_sum_of_subset_of_nonneg hi (fun i _ _ => hp i))
  refine sum_le_sum fun p hm => ?_
  obtain ⟨hq,h₁,h₂,_⟩ := h p hm
  have hl : ⌊a⌋₊ < p := by exact_mod_cast (Nat.floor_le ha).trans_lt h₁
  have hu : ⌊b⌋₊ < p := by exact_mod_cast (Nat.floor_le hb).trans_lt h₂
  have ht : (1:ℝ) ≤ ↑(N/p : ℕ) := by
    exact_mod_cast Nat.div_pos (mem_Ioc.mp (hi hm)).2 hq.pos
  unfold f
  rw [Nat.div_eq_of_lt hl,Nat.div_eq_of_lt hu,
    Nat.cast_zero,sub_zero,sub_zero,vonMangoldt_apply_prime hq]
  exact le_mul_of_one_le_left (log_nonneg (by exact_mod_cast hq.pos)) ht

theorem short_bound {a b x : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hx : a+b ≤ x)
    (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime ∧ a < p ∧ b < p ∧ (p:ℝ) ≤ a+b) :
    mass s ≤ b*(log x - log b + 1) + 3*log x := by
  have hp : 0 < a := by linarith
  have hh : 0 < a+b := by linarith
  have hl := log_le_log hh hx
  have hb' : 0 < b := by linarith
  have h₁ := (increment hp hh).2
  have he := (binomial hp.le hb'.le s h)
  have hg : mainTerm b = b*log b - b := rfl
  linarith [(real_bound ha).1,(real_bound hb).1,(real_bound (by linarith : 1 ≤ a+b)).2,
    mul_le_mul_of_nonneg_left hl hb'.le,log_le_log hp (by linarith : a ≤ x),
    log_le_log hb' (by linarith : b ≤ x)]

end
end Frontier.Reserve
