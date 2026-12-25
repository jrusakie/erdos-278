import Frontier.Compact.Constraints

/-! Each complete pattern of hits and misses has the same number
of realizations whenever the pairwise tests agree. -/
namespace Frontier.Orbit
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} {n a b : I → ℕ} {s : Finset I} {d : ℕ}

def Same (n : I → ℕ) (s : Finset I) (a b : I → ℕ) :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ e, e ∣ n i → e ∣ n j →
    (a i ≡ a j [MOD e] ↔ b i ≡ b j [MOD e])

def counts (n : I → ℕ) (d : ℕ) (a : I → ℕ) (u v : Finset I) :=
  (range d).filter fun x => (∀ i ∈ u, x ≡ a i [MOD n i]) ∧ (∀ j ∈ v, ¬ x ≡ a j [MOD n j])

theorem common (hn : ∀ i, 0 < n i) (hd : ∀ i ∈ s, n i ∣ d) (a : I → ℕ) :
    (counts n d a s ∅).card =
      if ∀ i ∈ s, ∀ j ∈ s, a i ≡ a j [MOD (n i).gcd (n j)] then d / spanOf n s else 0 := by
  split
  next hc =>
    obtain ⟨y,hy⟩ := Compact.simultaneous hn hc
    have hh : counts n d a s ∅ = (range d).filter fun x => x % spanOf n s = y % spanOf n s := by
      ext x
      simp only [counts,mem_filter,notMem_empty,false_implies,implies_true,and_true]
      refine and_congr_right fun _ => ?_
      change _ ↔ x ≡ y [MOD spanOf n s]
      rw [← agree_lcm]
      exact ⟨fun h i hi => (h i hi).trans (hy i hi).symm,
        fun h i hi => Nat.ModEq.trans (h i hi) (hy i hi)⟩
    rw [hh,card_filter]
    exact constant_project (show spanOf n s ∣ d from lcm_dvd hd) (Nat.mod_lt _ (span_pos hn s))
  next hc =>
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    intro x h
    have hx := (mem_filter.mp h).2.1
    exact hc fun i hi j hj => ((hx i hi).symm.of_dvd (Nat.gcd_dvd_left _ _)).trans
      ((hx j hj).of_dvd (Nat.gcd_dvd_right _ _))

theorem partition (n : I → ℕ) (d : ℕ) (a : I → ℕ) (u v : Finset I) (i : I) :
    (counts n d a (insert i u) v).card + (counts n d a u (insert i v)).card =
    (counts n d a u v).card := by
  have he := card_filter_add_card_filter_not (s := counts n d a u v) (fun x => x ≡ a i [MOD n i])
  refine Eq.trans ?_ he
  congr 2
  · ext x
    simp only [counts,mem_filter,forall_mem_insert]
    tauto
  · ext x
    simp only [counts,mem_filter,forall_mem_insert]
    tauto

theorem atoms (hn : ∀ i, 0 < n i) (hd : ∀ i ∈ s, n i ∣ d) (h : Same n s a b)
    {u v : Finset I} (hu : u ⊆ s) (hv : v ⊆ s) :
    (counts n d a u v).card = (counts n d b u v).card := by
  induction v using Finset.induction_on generalizing u with
  | empty =>
    have hd' := fun i hi => hd i (hu hi)
    rw [common hn hd',common hn hd']
    refine if_congr ?_ rfl rfl
    refine forall_congr' fun i => forall_congr' fun hi =>
      forall_congr' fun j => forall_congr' fun hj => ?_
    exact h i (hu hi) j (hu hj) _ (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  | @insert i v _ ih =>
    obtain ⟨hi,hv'⟩ := insert_subset_iff.mp hv
    have hh := partition n d a u v i
    rw [ih (insert_subset hi hu) hv',ih hu hv'] at hh
    exact Nat.add_left_cancel (hh.trans (partition n d b u v i).symm)

theorem realize (hn : ∀ i, 0 < n i) (hd : ∀ i ∈ s, n i ∣ d) (h : Same n s a b)
    {x : ℕ} (hx : x < d) :
    ∃ y < d, ∀ i ∈ s, (x ≡ a i [MOD n i] ↔ y ≡ b i [MOD n i]) := by
  let u := s.filter fun i => x ≡ a i [MOD n i]
  let v := s.filter fun i => ¬ x ≡ a i [MOD n i]
  have hp : (counts n d a u v).Nonempty :=
    ⟨x,mem_filter.mpr ⟨mem_range.mpr hx,fun _ hi => (mem_filter.mp hi).2,
      fun _ hi => (mem_filter.mp hi).2⟩⟩
  have he := atoms hn hd h (show u ⊆ s from filter_subset _ _) (show v ⊆ s from filter_subset _ _)
  obtain ⟨y,hy⟩ := card_pos.mp ((card_pos.mpr hp).trans_eq he)
  obtain ⟨hy,h₁,h₂⟩ := mem_filter.mp hy
  exact ⟨y,mem_range.mp hy,fun i hi => ⟨fun hh => h₁ i (mem_filter.mpr ⟨hi,hh⟩),
    fun hh => by_contra fun hn => h₂ i (mem_filter.mpr ⟨hi,hn⟩) hh⟩⟩

end
end Frontier.Orbit
