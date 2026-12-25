import Frontier.Hybrid.Harmonic

/-! Counts for actual generated lists, before any pruning. -/
namespace Frontier.Hybrid
open Finset
variable {I : Type*} [LinearOrder I]
variable {a u : I → ℕ} {l : List I} {S : Finset I} {q m k : ℕ}

theorem update_weight {i : I} (hi : i ∉ S) (a : I → ℕ) (j : ℕ) :
    weight (insert i S) (Function.update a i j) = (j+1) * weight S a := by
  rw [weight,prod_insert hi,Function.update_self]
  congr 1
  apply prod_congr rfl
  intro t ht
  rw [Function.update_of_ne (show t ≠ i by rintro rfl; contradiction)]

theorem generate_upper (hl : l.Nodup) (hq : 0 < q) (h : a ∈ Compact.generate u l q) :
    weight l.toFinset a ≤ q := by
  induction l generalizing a q with
  | nil => simpa [weight]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    have hh : j+1 ≤ q := (lt_min_iff.mp (List.mem_range.mp hj)).1
    have hg := ih hl (Nat.div_pos hh (Nat.succ_pos _)) hb
    rw [List.toFinset_cons,update_weight (by simpa using hi),Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos j)).mp hg

theorem weighted (u : I → ℕ) (hl : l.Nodup) (m : ℕ) (hq : q ≤ 2^k) :
    ((Compact.generate u l q).map fun a => m / weight l.toFinset a).sum ≤
      m * (k+1)^l.length := by
  induction l generalizing q m with
  | nil => simp [Compact.generate,weight]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have hni : i ∉ l.toFinset := by simpa using hi
    rw [Compact.generate,sum_flat,sum_list_range,List.toFinset_cons,List.length_cons]
    calc
      _ ≤ ∑ j ∈ range (min q (u i)), (m / (j+1)) * (k+1)^l.length := by
        apply sum_le_sum
        intro j _
        simp only [List.map_map,Function.comp_def,update_weight hni,← Nat.div_div_eq_div_mul]
        exact ih hl _ ((Nat.div_le_self _ _).trans hq)
      _ = (∑ j ∈ range (min q (u i)), m / (j+1)) * (k+1)^l.length := (sum_mul _ _ _).symm
      _ ≤ m * (k+1)^(l.length+1) := by
        rw [pow_succ',← mul_assoc]
        exact Nat.mul_le_mul_right _ (harmonic_le _ ((min_le_left _ _).trans hq))

theorem length_generate (u : I → ℕ) (hl : l.Nodup) (hp : 0 < q) (hq : q ≤ 2^k) :
    (Compact.generate u l q).length ≤ q * (k+1)^l.length := by
  rw [← list_ones]
  apply le_trans _ (weighted u hl q hq)
  exact list_compare fun _ ha =>
    Nat.div_pos (generate_upper hl hp ha) (weight_pos _ _)

theorem limited_upper (hp : 0 < q) (ha : a ∈ limited S q) : weight S a ≤ q := by
  have hh := generate_upper (sort_nodup S (· ≤ ·)) hp ha
  rwa [sort_toFinset] at hh

theorem length_limited (S : Finset I) (hp : 0 < q) (hq : q ≤ 2^k) :
    (limited S q).length ≤ q * (k+1)^S.card := by
  simpa only [limited,length_sort] using length_generate (fun _ => q) (sort_nodup S (· ≤ ·)) hp hq

theorem weighted_limited (S : Finset I) (m : ℕ) (hq : q ≤ 2^k) :
    ((limited S q).map fun a => m / weight S a).sum ≤ m * (k+1)^S.card := by
  simpa only [limited,length_sort,sort_toFinset] using
    weighted (fun _ => q) (sort_nodup S (· ≤ ·)) m hq

end Frontier.Hybrid
