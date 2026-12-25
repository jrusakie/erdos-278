import Frontier.Tree

/-!
Two directions of the induction. An entry certifies an actual assignment.
For every assignment one entry is no worse on the entire interface.
-/
namespace Frontier
open Finset
variable {I : Type*} [DecidableEq I] {n : I → ℕ}

theorem stitch_profile (hn : ∀ i, 0 < n i)
    {s t : Finset I} (hst : Disjoint s t)
    {d : ℕ} (hd : d ∣ spanOf n (s ∪ t)) (a b : I → ℕ) :
    let p := spanOf n s
    let q := spanOf n t
    let m := middle p q d
    profile n (s ∪ t) d (stitch s a b) = combine p q d
      (profile n s (p.gcd m) a) (profile n t (q.gcd m) b) := by
  have ha : ∀ i ∈ s, stitch s a b i = a i := fun i hi => ite_eq_left hi
  have hb : ∀ i ∈ t, stitch s a b i = b i :=
    fun i hi => ite_eq_right (fun hs => disjoint_left.mp hst hs hi)
  dsimp only
  rw [profile_merge hn s t hd, agree n s ha, agree n t hb]

theorem sound (hn : ∀ i, 0 < n i) (T : Plan I) (hT : T.Valid)
    {d : ℕ} (hd : d ∣ spanOf n T.rows) {x : Entry I} (hx : x ∈ table n T d) :
    x.vec = profile n T.rows d x.lab := by
  induction T generalizing d x with
  | empty =>
    rw [table] at hx
    have hm := prune_subset _ _ hx
    obtain rfl := List.mem_singleton.mp hm
    exact (profile_empty n _ hd).symm
  | one i =>
    rw [table] at hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (prune_subset _ _ hx)
    simp only [Plan.rows, span_one] at hd
    rw [Plan.rows, profile_one hn i hd]
    simp only [Nat.mod_eq_of_lt (List.mem_range.mp ha)]
  | fork L R hl hr =>
    rw [Plan.Valid] at hT
    rw [Plan.rows] at hd ⊢
    rw [table] at hx
    obtain ⟨a, ha, hb'⟩ := List.mem_flatMap.mp (prune_subset _ _ hx)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
    have hpos := Nat.pos_of_dvd_of_pos hd (span_pos hn _)
    have hla := hl hT.1 (Nat.gcd_dvd_left _ _) ha
    have hrb := hr hT.2.1 (Nat.gcd_dvd_left _ _) hb
    rw [glue_vec hpos, hla, hrb]
    exact (stitch_profile hn hT.2.2 hd _ _).symm

theorem complete (hn : ∀ i, 0 < n i) (T : Plan I)
    {d : ℕ} (hd : d ∣ spanOf n T.rows) (a : I → ℕ) :
    ∃ x ∈ table n T d, Below d x.vec (profile n T.rows d a) := by
  induction T generalizing d with
  | empty =>
    rw [table, Plan.rows, profile_empty n a hd]
    exact prune_covers d _ List.mem_cons_self
  | one i =>
    rw [table, Plan.rows]
    simp only [Plan.rows, span_one] at hd
    rw [profile_one hn i hd]
    have hpos := Nat.pos_of_dvd_of_pos hd (hn i)
    apply prune_covers d _ (x := ⟨unitVec (n i) d (a i % d), fun _ => a i % d⟩)
    exact List.mem_map.mpr ⟨a i % d, List.mem_range.mpr (Nat.mod_lt _ hpos), rfl⟩
  | fork L R hl hr =>
    rw [Plan.rows] at hd ⊢
    let p := spanOf n L.rows
    let q := spanOf n R.rows
    let m := middle p q d
    obtain ⟨x, hx, hx'⟩ := hl (Nat.gcd_dvd_left p m)
    obtain ⟨y, hy, hy'⟩ := hr (Nat.gcd_dvd_left q m)
    have hmem : glue L.rows p q d x y ∈ splice L.rows p q d
        (table n L (p.gcd m)) (table n R (q.gcd m)) :=
      List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩
    obtain ⟨w, hw, hle⟩ := prune_covers d _ hmem
    rw [table, profile_merge hn _ _ hd]
    refine ⟨w, hw, hle.trans ?_⟩
    rw [glue_vec (Nat.pos_of_dvd_of_pos hd (span_pos hn _))]
    exact combine_mono (span_pos hn _) (span_pos hn _) hx' hy'

theorem root_optimal (hn : ∀ i, 0 < n i) (T : Plan I) (hT : T.Valid) :
    (profile n T.rows 1 (witness n T) 0 = holes n T) ∧
    (∀ a, holes n T ≤ profile n T.rows 1 a 0) := by
  constructor
  · obtain ⟨x, hx, _⟩ := complete hn T (one_dvd _) (fun _ => 0)
    rw [witness, holes, is_winner hx, sound hn T hT (one_dvd _) hx]
  · intro a
    obtain ⟨x, hx, hle⟩ := complete hn T (one_dvd _) a
    rw [holes, is_winner hx]
    exact hle 0 Nat.zero_lt_one

omit [DecidableEq I] in
theorem scalar_count (s : Finset I) (a : I → ℕ) :
    profile n s 1 a 0 = ∑ x ∈ range (spanOf n s), free n s a x := by
  simp [profile, project, Nat.mod_one]

end Frontier
