import Frontier.Statement

/-! Any valid binary tree gives an attaining choice and a universal bound.
For the public value use the descending list, accumulating the smallest rows first. -/
namespace Frontier
open Finset Filter CongruenceCovering
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
/-- If M is any exterior period, each retained label already lies in
the shared part of the row. This applies to every intermediate record. -/
theorem reduced {n : I → ℕ} (hn : ∀ i, 0 < n i) {T : Plan I} (ht : T.Valid)
    {d : ℕ} (hd : d ∣ spanOf n T.rows) {x : Entry I} (hx : x ∈ table n T d)
    {i : I} (hi : i ∈ T.rows) {M : ℕ} (hm : d ∣ M)
    (ho : ∀ j ∈ T.rows, j ≠ i → n j ∣ M) : x.lab i < (n i).gcd M := by
  induction T generalizing d x with
  | empty => simp [Plan.rows] at hi
  | one j =>
    rw [Plan.rows, mem_singleton] at hi
    subst j
    rw [table] at hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (prune_subset _ _ hx)
    simp only [Plan.rows, span_one] at hd
    exact lt_of_lt_of_le (List.mem_range.mp ha)
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (hn i)) (Nat.dvd_gcd hd hm))
  | fork L R hl hr =>
    rw [Plan.Valid] at ht
    rw [Plan.rows] at hi ho
    rw [table] at hx
    obtain ⟨a, ha, hb'⟩ := List.mem_flatMap.mp (prune_subset _ _ hx)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
    change stitch L.rows a.lab b.lab i < _
    rcases mem_union.mp hi with hi|hi
    · have hq : spanOf n R.rows ∣ M :=
        Finset.lcm_dvd fun j hj => ho j (mem_union_right _ hj)
          (fun he => disjoint_left.mp ht.2.2 hi (he ▸ hj))
      rw [stitch,ite_eq_left hi]
      exact hl ht.1 (Nat.gcd_dvd_left _ _) ha hi
        ((Nat.gcd_dvd_right _ _).trans (Nat.lcm_dvd ((Nat.gcd_dvd_right _ _).trans hq) hm))
        (fun j hj => ho j (mem_union_left _ hj))
    · have hp : spanOf n L.rows ∣ M :=
        Finset.lcm_dvd fun j hj => ho j (mem_union_left _ hj)
          (fun he => disjoint_left.mp ht.2.2 (he ▸ hj) hi)
      rw [stitch,ite_eq_right (fun h => disjoint_left.mp ht.2.2 h hi)]
      exact hr ht.2.1 (Nat.gcd_dvd_left _ _) hb hi
        ((Nat.gcd_dvd_right _ _).trans (Nat.lcm_dvd ((Nat.gcd_dvd_left _ _).trans hp) hm))
        (fun j hj => ho j (mem_union_right _ hj))

omit [Fintype I] in
theorem witness_reduced {n : I → ℕ} (hn : ∀ i, 0 < n i) {T : Plan I} (ht : T.Valid)
    {i : I} (hi : i ∈ T.rows) :
    witness n T i < (n i).gcd (spanOf n (T.rows.erase i)) := by
  obtain ⟨x,hx,_⟩ := complete hn T (one_dvd _) (fun _ => 0)
  rw [witness,is_winner hx]
  exact reduced hn ht (one_dvd _) hx hi (one_dvd _)
    (fun j hj h => dvd_lcm (mem_erase.mpr ⟨h,hj⟩))

def chosen (n : I → ℕ) (T : Plan I) : I → ℤ :=
  fun i => (witness n T i : ℤ)

noncomputable def value (n : I → ℕ) (T : Plan I) : ℝ :=
  ((period n - holes n T : ℕ) : ℝ) / period n

theorem certificate {n : I → ℕ} (hn : ∀ i, 0 < n i) {T : Plan I}
    (hv : T.Valid) (hall : T.rows = univ) :
    count n (chosen n T) = period n - holes n T ∧
    ∀ a : I → ℤ, count n a ≤ period n - holes n T := by
  obtain ⟨hl,hu⟩ := root_optimal hn T hv
  rw [hall] at hl hu
  constructor
  · have h := lift_complement n (witness n T)
    rw [hl] at h
    exact Nat.eq_sub_of_add_eq h
  · intro a
    have h := tally_complement (reduce_iff hn a)
    have hh := hu (reduce n a)
    omega

theorem attained {n : I → ℕ} (hn : ∀ i, 0 < n i) {T : Plan I}
    (hv : T.Valid) (hall : T.rows = univ) :
    HasNatDensity {x : ℕ | Covered n (chosen n T) x} (value n T) ∧
    ∀ a : I → ℤ, dens n a ≤ value n T := by
  obtain ⟨h,hh⟩ := certificate hn hv hall
  constructor
  · rw [value, ← h]
    exact limits hn _
  · intro a
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hh a)) (Nat.cast_nonneg _)

theorem greatest {n : I → ℕ} (hn : ∀ i, 0 < n i) {T : Plan I}
    (hv : T.Valid) (hall : T.rows = univ) :
    IsGreatest {δ : ℝ | ∃ a : I → ℤ,
      HasNatDensity {x : ℕ | Covered n a x} δ} (value n T) := by
  obtain ⟨h,hh⟩ := attained hn hv hall
  refine ⟨⟨chosen n T, h⟩, ?_⟩
  rintro δ ⟨a, ha⟩
  rw [← tendsto_nhds_unique (limits hn a) ha]
  exact hh a

theorem order_independent {n : I → ℕ} (hn : ∀ i, 0 < n i) {S T : Plan I}
    (hs : S.Valid) (hS : S.rows = univ) (ht : T.Valid) (hT : T.rows = univ) :
    holes n S = holes n T := by
  have ha := root_optimal hn S hs
  have hb := root_optimal hn T ht
  rw [hS] at ha
  rw [hT] at hb
  exact le_antisymm ((ha.2 _).trans_eq hb.1) ((hb.2 _).trans_eq ha.1)

def canonical (A : Finset ℕ) : Plan ↥A :=
  Plan.ofList ((univ : Finset ↥A).sort (· ≥ ·))

theorem canonical_valid (A : Finset ℕ) : (canonical A).Valid :=
  Plan.ofList_valid _ (sort_nodup _ _)

theorem canonical_rows (A : Finset ℕ) : (canonical A).rows = univ := by
  rw [canonical, Plan.ofList_rows, sort_toFinset]

end Frontier

namespace Erdos278
open CongruenceCovering Frontier

/-- Arithmetic answer independent of the extremum predicate. -/
noncomputable def erdos_278.parts.i.answer (A : Finset ℕ) : ℝ :=
  value (fun n : ↥A => n.val) (canonical A)

/-- A computed integer representative per member. -/
def residues (A : Finset ℕ) : ↥A → ℤ := chosen (fun n : ↥A => n.val) (canonical A)

theorem residues_reduced (A : Finset ℕ) (hA : ∀ n ∈ A, 0 < n) (i : ↥A) :
    0 ≤ residues A i ∧ residues A i <
      ((i.val.gcd (spanOf (fun n : ↥A => n.val) (Finset.univ.erase i)) : ℕ) : ℤ) := by
  have he := witness_reduced (n := fun n : ↥A => n.val)
    (fun i => hA i.val i.property) (canonical_valid A)
    (i := i) (by rw [canonical_rows]; exact Finset.mem_univ _)
  rw [canonical_rows] at he
  exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr he⟩

theorem erdos_278_witness (A : Finset ℕ) (hA : ∀ n ∈ A, 0 < n) :
    HasNatDensity {x : ℕ | Covered (fun n : ↥A => n.val) (residues A) x}
      (erdos_278.parts.i.answer A) :=
  (attained (n := fun n : ↥A => n.val) (fun i => hA i.val i.property)
    (canonical_valid A) (canonical_rows A)).1

-- The following statement is from Formal Conjectures. See NOTICE and the bridge.
theorem erdos_278.parts.i (A : Finset ℕ) (hA : ∀ n ∈ A, 0 < n) :
    IsGreatest {δ : ℝ | ∃ a : ↥A → ℤ,
      HasNatDensity {x : ℕ | Covered (fun n : ↥A => n.val) a x} δ}
      (erdos_278.parts.i.answer A) := by
  exact greatest (n := fun n : ↥A => n.val) (fun i => hA i.val i.property)
    (canonical_valid A) (canonical_rows A)

end Erdos278
