import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith

/-! The 2,3,5,30 combination in Chebyshev's elementary estimates.
The only interval needed below is (x,1.21x] for all sufficiently large x. -/
namespace Frontier.Forcing
open Finset Real Chebyshev
open ArithmeticFunction hiding log id
open scoped Classical
noncomputable section

def logs (n : ℕ) := ∑ m ∈ range n, log (↑(m+1 : ℕ) : ℝ)
def G (x : ℝ) := logs ⌊x⌋₊
def F (x : ℝ) := G x - G (x/2) - G (x/3) - G (x/5) + G (x/30)

theorem log_lattice {n N : ℕ} (h : n ≤ N) :
    logs n = ∑ i ∈ Ioc 0 N, (↑(n / i : ℕ) : ℝ) * Λ i := by
  have he (m : ℕ) (hm : m < n) :
      log (↑(m+1 : ℕ) : ℝ) = ∑ i ∈ Ioc 0 N, if i ∣ m+1 then Λ i else 0 := by
    have hh : {i ∈ Ioc 0 N | i ∣ m+1} = (m+1).divisors := by
      ext i
      rw [mem_filter,mem_Ioc,Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,Nat.succ_ne_zero _⟩,
        fun hh => ⟨⟨Nat.pos_of_dvd_of_pos hh.1 (Nat.succ_pos _),
          (Nat.le_of_dvd (Nat.succ_pos _) hh.1).trans (hm.trans_le h)⟩,hh.1⟩⟩
    rw [← sum_filter,hh,vonMangoldt_sum]
  rw [logs,sum_congr rfl (fun m hm => he m (mem_range.mp hm)),sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,sum_const,Nat.card_multiples,nsmul_eq_mul]

def mask (k : ℕ) : ℝ :=
  (k : ℝ) - ↑(k/2 : ℕ) - ↑(k/3 : ℕ) - ↑(k/5 : ℕ) + ↑(k/30 : ℕ)

theorem bit (k : ℕ) : mask k = 0 ∨ mask k = 1 := by
  have table : ∀ i : Fin 30, (i.val = i.val/2 + i.val/3 + i.val/5 ∨
      i.val = i.val/2 + i.val/3 + i.val/5+1) := by decide
  have h := table ⟨k%30,Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have hh : k+k/30 = k/2+k/3+k/5 ∨ k+k/30 = k/2+k/3+k/5+1 := by
    have h₂ : k/2 = k%30/2 + 15*(k/30) := by omega
    have h₃ : k/3 = k%30/3 + 10*(k/30) := by omega
    have h₅ : k/5 = k%30/5 + 6*(k/30) := by omega
    omega
  have hr : (k : ℝ) + ↑(k/30 : ℕ) = ↑(k/2 : ℕ)+↑(k/3 : ℕ)+↑(k/5 : ℕ) ∨
      (k : ℝ) + ↑(k/30 : ℕ) = ↑(k/2 : ℕ)+↑(k/3 : ℕ)+↑(k/5 : ℕ)+1 := by
    exact_mod_cast hh
  unfold mask
  rcases hr with h|h
  · left; linarith
  · right; linarith

theorem bit_one (k : ℕ) (hp : 0 < k) (hle : k < 6) : mask k = 1 := by
  have he : k = k/2+k/3+k/5+1 := by omega
  have hr : (k : ℝ) = ↑(k/2 : ℕ)+↑(k/3 : ℕ)+↑(k/5 : ℕ)+1 := by exact_mod_cast he
  rw [mask,show k/30 = 0 by omega,Nat.cast_zero]
  linarith

theorem mask_sum (x : ℝ) :
    F x = ∑ i ∈ Ioc 0 ⌊x⌋₊, mask (⌊x⌋₊/i) * Λ i := by
  unfold F G
  simp only [Nat.floor_div_ofNat]
  rw [log_lattice (le_refl ⌊x⌋₊),log_lattice (Nat.div_le_self ⌊x⌋₊ 2),
    log_lattice (Nat.div_le_self ⌊x⌋₊ 3),log_lattice (Nat.div_le_self ⌊x⌋₊ 5),
    log_lattice (Nat.div_le_self ⌊x⌋₊ 30),
    ← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [mask,Nat.div_div_eq_div_mul,Nat.mul_comm i,sub_mul,add_mul]

theorem F_le (x : ℝ) : F x ≤ ψ x := by
  rw [mask_sum,psi]
  apply sum_le_sum
  intro i _
  rcases bit (⌊x⌋₊/i) with h|h <;> simp [h]

theorem psi_le_next (x : ℝ) : ψ x ≤ F x + ψ (x/6) := by
  have he : ψ (x/6) = ∑ i ∈ Ioc 0 ⌊x⌋₊, if i ≤ ⌊x⌋₊/6 then Λ i else 0 := by
    rw [psi,Nat.floor_div_ofNat,← sum_filter]
    congr 1
    ext i
    simp only [mem_filter,mem_Ioc]
    omega
  rw [he,mask_sum,psi,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  obtain ⟨hi,hj⟩ := mem_Ioc.mp hi
  by_cases hh : i ≤ ⌊x⌋₊/6
  · rcases bit (⌊x⌋₊/i) with h|h <;> simp [hh,h]
  · have hp : 0 < ⌊x⌋₊/i := Nat.div_pos hj hi
    have ht : ⌊x⌋₊/i < 6 := (Nat.div_lt_iff_lt_mul hi).mpr (by omega)
    rw [bit_one _ hp ht,one_mul,ite_eq_right hh,add_zero]

end
end Frontier.Forcing
