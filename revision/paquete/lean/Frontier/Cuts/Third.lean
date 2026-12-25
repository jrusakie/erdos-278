import Frontier.Cuts.Charges

/-! Three simultaneous hits cost at most 4/N³ even though
nonadjacent rows can have very large common factors. -/
namespace Frontier.Cuts
open Finset Six Compact Peel
open scoped Classical
noncomputable section

variable {r N B : ℕ} {F : Fin r → Fin r → Prop} {n a b : Fin r → ℕ}
variable {i j k : Fin r} {e : Fin r × Fin r}

def crowd (n b : Fin r → ℕ) (e : Fin r × Fin r) (k : Fin r) :=
  joint n b e ∩ mark n univ b k

theorem Model.triple_span (h : Model F n N B)
    (hij : (n i).gcd (n j) = 2) (hik : (n i).gcd (n k) = 2)
    (hjk : (n j).gcd (n k) = 2) :
    N^3 ≤ 4 * spanOf n ({i} ∪ {j} ∪ {k}) := by
  have hd : (spanOf n ({i} ∪ {j})).gcd (n k) ∣ 2 :=
    gcd_union_cap h.live (by rw [span_one,hik])
      (by simp [hjk])
  rw [span_union,span_one,span_one] at hd
  have hp := Nat.le_of_dvd (by decide : 0 < 2) hd
  rw [span_union,span_union,span_one,span_one,span_one]
  have hu := Nat.gcd_mul_lcm (n i) (n j)
  rw [hij] at hu
  calc
    N^3 = N*N*N := by ring
    _ ≤ n i * n j * n k := Nat.mul_le_mul (Nat.mul_le_mul (h.low i) (h.low j)) (h.low k)
    _ = 2 * (((n i).lcm (n j)).gcd (n k) * ((n i).lcm (n j)).lcm (n k)) := by
      rw [Nat.gcd_mul_lcm,← mul_assoc,hu]
    _ ≤ 2 * (2 * ((n i).lcm (n j)).lcm (n k)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp)
    _ = _ := by ring

theorem Model.third (h : Model F n N B) (he : e ∈ pending F a)
    (hk : k ≠ e.1) (hl : k ≠ e.2) :
    share n (crowd n (paint a) e k) ≤ 4/(N:ℝ)^3 := by
  obtain ⟨i,j⟩ := e
  obtain ⟨hij,hp⟩ := mem_pending.mp he
  let T : Finset (Fin r) := {i} ∪ {j} ∪ {k}
  have ht : T.Nonempty := ⟨i, by simp [T]⟩
  have hs : crowd n (paint a) (i,j) k = T.inf' ht (mark n univ (paint a)) := by
    ext x
    simp [T,crowd,joint,mem_rows,mark,period,hij,and_left_comm,and_assoc,and_comm]
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr h.pos
  have ht' := span_pos h.live T
  have hu : spanOf n T ∣ period n :=
    lcm_dvd fun _ _ => dvd_lcm (mem_univ _)
  rw [share,hs,intersection h.live (subset_univ _) ht,term]
  split
  next hc =>
    have hh := h.triple_span (h.edge i j hij hp.1)
      (h.divisor (i:=i) (j:=k) (a:=a) (Ne.symm hk) (hc i (by simp [T]) k (by simp [T])))
      (h.divisor (i:=j) (j:=k) (a:=a) (Ne.symm hl) (hc j (by simp [T]) k (by simp [T])))
    change ((period n / spanOf n T : ℕ) : ℝ) / ↑(period n) ≤ _
    rw [Six.part (show 0 < period n from span_pos h.live _) ht' hu,
      div_le_div_iff₀ (Nat.cast_pos.mpr ht') (pow_pos hN 3),one_mul]
    exact_mod_cast hh
  rw [Nat.cast_zero,zero_div]
  positivity

end
end Frontier.Cuts
