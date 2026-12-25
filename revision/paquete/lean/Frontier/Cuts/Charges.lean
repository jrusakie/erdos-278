import Frontier.Cuts.Incidence

/-! Pair charges in density units. -/
namespace Frontier.Cuts
open Finset Six Compact Peel
open scoped Classical
noncomputable section

variable {r N B : ℕ} {F : Fin r → Fin r → Prop} {n a b : Fin r → ℕ}
variable {i j k : Fin r} {e : Fin r × Fin r}

def mass (n : Fin r → ℕ) := ∑ i, 1/(n i:ℝ)
def share (n : Fin r → ℕ) (s : Finset ℕ) := (s.card:ℝ) / period n

theorem Model.counts (h : Model F n N B) (a : Fin r → ℕ) :
    (∑ e ∈ pending F a, (solo n (paint a) e).card) + 2 * (area n univ (paint a)).card ≤
        2 * (∑ i, period n / n i) ∧
    2 * (∑ i, period n / n i) ≤
      (∑ e ∈ pending F a, (joint n (paint a) e).card) + 2 * (area n univ (paint a)).card := by
  rw [h.solo_sum,h.pair_sum,← single_sum h.live (paint a),← union_sum n (paint a),
    Finset.mul_sum,Finset.mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact ⟨sum_le_sum fun x _ => (local_counts _).1,sum_le_sum fun x _ => (local_counts _).2⟩

theorem mass_eq (hn : ∀ i, 0 < n i) : mass n = ((∑ i, period n / n i : ℕ) : ℝ) / period n := by
  have hp : 0 < period n := span_pos hn _
  rw [mass,Nat.cast_sum,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [← div_eq_mul_inv]
  exact (Six.part hp (hn i) (dvd_lcm (mem_univ i))).symm

theorem Model.bounds (h : Model F n N B) (a : Fin r → ℕ) :
    (∑ e ∈ pending F a, share n (solo n (paint a) e)) ≤
        2 * (mass n - fraction n (paint a) univ) ∧
    2 * (mass n - fraction n (paint a) univ) ≤
      ∑ e ∈ pending F a, share n (joint n (paint a) e) := by
  have hp : 0 < period n := span_pos h.live _
  have hp' : (0:ℝ) < period n := Nat.cast_pos.mpr hp
  rw [mass_eq h.live,mul_sub,le_sub_iff_add_le,sub_le_iff_le_add,fraction]
  have hv (u : Fin r × Fin r → Finset ℕ) :
      ∑ e ∈ pending F a, share n (u e) =
        ((∑ e ∈ pending F a, (u e).card : ℕ) : ℝ) / period n := by
    simp only [share,div_eq_mul_inv,← sum_mul,Nat.cast_sum]
  rw [hv (solo n (paint a)),hv (joint n (paint a))]
  simp only [← mul_div_assoc,← add_div,
    show spanOf n univ = period n by rfl,div_le_div_iff_of_pos_right hp']
  exact_mod_cast h.counts a

theorem Model.pair (h : Model F n N B) (he : e ∈ pending F a) :
    share n (joint n (paint a) e) = 2/((n e.1:ℝ)*n e.2) := by
  obtain ⟨i,j⟩ := e
  obtain ⟨hi,hg⟩ := mem_pending.mp he
  have hm := (h.keep hi).mpr hg
  have hh : joint n (paint a) (i,j) =
      mark n univ (paint a) i ∩ mark n univ (paint a) j := by
    ext x
    simp [joint,mem_rows,mark,period,hi,and_left_comm,and_assoc]
  have hp : 0 < period n := span_pos h.live _
  have hl : 0 < Six.pair n i j := Nat.lcm_pos (h.live i) (h.live j)
  rw [share,hh,overlap h.live hm,Six.part hp hl (Six.divisor n i j)]
  have heq := Nat.gcd_mul_lcm (n i) (n j)
  rw [h.divisor hi hm] at heq
  change 1 / (((n i).lcm (n j) : ℕ) : ℝ) = 2/((n i:ℝ)*n j)
  rw [← Nat.cast_mul,← heq,Nat.cast_mul]
  push_cast
  ring

end
end Frontier.Cuts
