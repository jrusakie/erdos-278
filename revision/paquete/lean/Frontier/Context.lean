import Frontier.Distinct.Mapping
import Frontier.Distinct.Supply

namespace Frontier
variable {d P : ℕ} {u v : Vector}

/-- Same optimum in every context, after allowing all exterior
residues to be chosen anew. No positivity is needed on individual cells. -/
theorem reoptimized_iff (hp : 0 < P) (hd : d ∣ P) :
    TailLe P d {u} v ∧ TailLe P d {v} u ↔ Equivalent d v u := by
  rw [tails_iff hp hd, tails_iff hp hd]
  exact Relabel.rigidity (Nat.pos_of_dvd_of_pos hd hp)

open Detection

/-- Distinct exterior moduli, all fresh, suffice to detect equivalence
for *every* prefix period. This is a two-way comparison of two
profiles, not a necessity claim about pruning an arbitrary menu. -/
theorem reoptimized_distinct_iff (hp : 0 < P) (hd : d ∣ P) :
    DistinctTailLe P d {u} v ∧ DistinctTailLe P d {v} u ↔ Equivalent d v u := by
  constructor
  · intro h
    have hm := Nat.le_antisymm (total_le hp hd h.2) (total_le hp hd h.1)
    have hd' := Nat.pos_of_dvd_of_pos hd hp
    by_cases hv : 0 < mass d v
    · obtain ⟨C,hC,p,a,hp',hl,ha,hh⟩ := sufficient hp hd' (4 * mass d v + 1) (spare d) v
      let _ : Fintype C := hC
      classical
      exact lex_rigid hd' (testing hp hd h.1) (testing hp hd h.2) hp' hl ha hh hv hm
    · have he (w : Vector) (hw : mass d w = 0) : live d w = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz
        rw [mass_live] at hw
        exact (Finset.mem_filter.mp hz).2 ((Finset.sum_eq_zero_iff.mp hw) z hz)
      have hv' := he v (Nat.eq_zero_of_not_pos hv)
      have hu' := he u (hm.symm.trans (Nat.eq_zero_of_not_pos hv))
      exact ⟨id, by simp [Carries,hv',hu']⟩
  · intro h
    have hh := (reoptimized_iff hp hd).mpr h
    exact ⟨hh.1.distinct,hh.2.distinct⟩

end Frontier
