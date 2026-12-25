import Frontier.Abundant.Answer

/-! Every counted value gives a different covered density, and
in this regime there are always strictly positive holes. -/
namespace Frontier.Abundant
open Finset Orbit Anchor
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
variable {H : Finset I} {D : Finset ℕ} {M : ℕ}
open Filter CongruenceCovering
variable [Fintype I]

def coveredValue (n : I → ℕ) (k : ℕ) : ℝ := ((period n - k : ℕ) : ℝ) / period n
def densities (n : I → ℕ) := (values n univ).image (coveredValue n)

theorem number_densities (hn : ∀ i, 0 < n i) :
    (densities n).card = (values n univ).card := by
  apply card_image_of_injOn
  intro k hk l hl he
  have hp : 0 < (period n : ℝ) := Nat.cast_pos.mpr (span_pos hn _)
  have he' : period n - k = period n - l :=
    Nat.cast_injective (R:=ℝ) ((div_left_inj' hp.ne').mp he)
  have hk' : k ≤ period n := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hk).1)
  have hl' : l ≤ period n := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hl).1)
  omega

theorem attained_minimal (hn : ∀ i, 0 < n i) {δ : ℝ} (hd : δ ∈ densities n) :
    ∃ a : I → ℕ, Minimal n univ a ∧
      HasNatDensity {x : ℕ | Covered n (fun i => (a i : ℤ)) x} δ := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hd
  obtain ⟨a,ha,he⟩ := (mem_filter.mp hk).2
  rw [clear_size] at he
  have hh := lift_complement n a
  rw [he] at hh
  refine ⟨a,ha,?_⟩
  rw [coveredValue,← Nat.eq_sub_of_add_eq hh]
  exact limits hn _

omit [Fintype I] in
theorem gap (hp : Private n s d) (a : I → ℕ) : 0 < (clear n s a).card := by
  rw [clear_size,profile_total hp.dpos]
  have hl := mem_range.mpr hp.dpos
  exact (Orbit.positive (Orbit.regular hp a) hl).trans_le
    (single_le_sum (f := profile n s d a) (fun _ _ => Nat.zero_le _) hl)

theorem no_cover (h : Recognized n univ) : answer n < 1 := by
  have hp := h.privatePart
  have hh := correct h
  have he := tendsto_nhds_unique
    (limits hp.pos (fun i => (residues n i : ℤ))) hh.2.1
  have hc := lift_complement n (residues n)
  have hg := gap hp (residues n)
  rw [clear_size] at hg
  rw [← he]
  exact (div_lt_one (by exact_mod_cast (show 0 < period n from span_pos hp.pos _))).mpr
    (Nat.cast_lt.mpr (by omega))

end
end Frontier.Abundant
