import Frontier.Six.Common
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! A pair of bags cannot be optimized independently. -/
namespace Frontier.Bags
open Finset Six Peel Compact
open scoped Classical
noncomputable section

def Best {I : Type*} [Fintype I] (n : I → ℕ) (v : ℝ) :=
  IsGreatest {x : ℝ | ∃ a : I → ℕ, x = fraction n a univ} v

theorem no_loss {I : Type*} [Fintype I] {n a : I → ℕ} (hn : ∀ i, 0 < n i)
    (ha : ∀ i j, i ≠ j → ¬ Meets n a i j) :
    Best n (∑ i, 1/(n i:ℝ)) := by
  have hp : 0 < period n := span_pos hn _
  have hs : (∑ i, 1/(n i:ℝ)) = ((∑ i, period n / n i : ℕ) : ℝ) / period n := by
    rw [Nat.cast_sum,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [← div_eq_mul_inv]
    exact (Six.part hp (hn i) (dvd_lcm (mem_univ i))).symm
  have hm (b : I → ℕ) : (∑ i, (mark n univ b i).card) = ∑ i, period n / n i :=
    sum_congr rfl fun i hi => mark_count hn hi _
  rw [hs]
  constructor
  · refine ⟨a,?_⟩
    rw [fraction,area_union,(Six.disjoint_iff (M:=mark n univ a)).mpr ?_,hm]
    · rfl
    exact fun i j he => disjoint_iff_inter_eq_empty.mpr <|
      not_nonempty_iff_eq_empty.mp fun hh => ha i j he
        ((mark_meeting hn (mem_univ i) (mem_univ j)).mp hh)
  rintro _ ⟨b,rfl⟩
  rw [fraction,area_union,← hm b]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) (by positivity)

def left3 : Fin 3 → ℕ := ![6,10,14]
def right3 : Fin 3 → ℕ := ![10,14,18]
def shared2 : Fin 2 → ℕ := ![10,14]
def all4 : Fin 4 → ℕ := ![6,10,14,18]
def hits4 : Fin 4 → ℕ := ![1,0,0,3]

theorem triangle {n : Fin 3 → ℕ} (hn : ∀ i, 0 < n i)
    (hc : ∀ i j, i ≠ j → (n i).gcd (n j) = 2)
    (hp : peak n 1 2) : Best n (Six.cap n (pair n 1 2)) := by
  have h := common_bound (by decide : 0 < 2) (by decide) hc hp
  obtain ⟨_,ho,_⟩ := common_labels (by decide : 0 < 2) (by decide) hn hc hp.1
  refine ⟨⟨_,((paid hn h _).2.mpr ⟨1,2,hp.1,rfl,ho⟩).symm⟩,?_⟩
  rintro _ ⟨a,rfl⟩
  exact (paid hn h a).1

theorem locals :
    Best left3 (204/630) ∧ Best right3 (138/630) ∧ Best shared2 (108/630) := by
  have hl := triangle (n:=left3) (by decide) (by decide) (by unfold peak; decide)
  have hr := triangle (n:=right3) (by decide) (by decide) (by unfold peak; decide)
  have hp := no_loss (a:=fun i => (i:Fin 2).val) (n:=shared2) (by decide)
    (by unfold Meets Nat.ModEq; decide)
  rw [show pair left3 1 2 = 70 by decide] at hl
  rw [show pair right3 1 2 = 126 by decide] at hr
  norm_num [Six.cap,Fin.sum_univ_succ,left3,right3,shared2,Fin.succ] at hl hr hp ⊢
  exact ⟨hl,hr,hp⟩

end
end Frontier.Bags
