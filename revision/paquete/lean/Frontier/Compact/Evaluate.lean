import Frontier.Compact.Constraints
import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-! Computing coverage without iterating through a period. -/
namespace Frontier.Compact
open Finset

variable {I : Type*} {n a : I → ℕ} {s t : Finset I}

def term (n : I → ℕ) (s t : Finset I) (a : I → ℕ) : ℕ :=
  if ∀ i ∈ t, ∀ j ∈ t, a i ≡ a j [MOD (n i).gcd (n j)] then
    spanOf n s / spanOf n t
  else 0

def volume (n : I → ℕ) (s : Finset I) (a : I → ℕ) : ℤ :=
  ∑ t ∈ s.powerset.filter (·.Nonempty), (-1:ℤ)^(t.card+1) * (term n s t a : ℤ)

def mark (n : I → ℕ) (s : Finset I) (a : I → ℕ) (i : I) :=
  (range (spanOf n s)).filter fun x => x ≡ a i [MOD n i]

theorem area_union (n : I → ℕ) (s : Finset I) (a : I → ℕ) :
    area n s a = s.biUnion (mark n s a) := by
  ext x
  simp only [in_area,mem_biUnion,mark,mem_filter,mem_range]
  exact ⟨fun ⟨h,i,hi,he⟩ => ⟨i,hi,h,he⟩,fun ⟨i,hi,h,he⟩ => ⟨h,i,hi,he⟩⟩

theorem in_marks {x : ℕ} (ht : t.Nonempty) :
    x ∈ t.inf' ht (mark n s a) ↔ x < spanOf n s ∧ ∀ i ∈ t, x ≡ a i [MOD n i] := by
  simp only [mem_inf', mark,mem_filter,mem_range]
  obtain ⟨i,hi⟩ := ht
  exact ⟨fun h => ⟨(h i hi).1,fun j hj => (h j hj).2⟩,
    fun ⟨h,hh⟩ j hj => ⟨h,hh _ hj⟩⟩

theorem intersection (hn : ∀ i, 0 < n i) (hs : t ⊆ s) (ht : t.Nonempty) :
    (t.inf' ht (mark n s a)).card = term n s t a := by
  rw [term]
  split
  next hc =>
    obtain ⟨y,hy⟩ := simultaneous hn hc
    have hh : t.inf' ht (mark n s a) =
        (range (spanOf n s)).filter fun x => x % spanOf n t = y % spanOf n t := by
      ext x
      rw [in_marks,mem_filter,mem_range]
      change _ ↔ _ ∧ x ≡ y [MOD spanOf n t]
      rw [← agree_lcm]
      exact and_congr_right fun _ =>
        ⟨fun h i hi => (h i hi).trans (hy i hi).symm,
          fun h i hi => Nat.ModEq.trans (h i hi) (hy i hi)⟩
    rw [hh,card_filter]
    exact constant_project (show spanOf n t ∣ spanOf n s from
      lcm_dvd fun _ h => dvd_lcm (hs h)) (Nat.mod_lt _ (span_pos hn t))
  next hc =>
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    intro x h
    have hx := (in_marks ht |>.mp h).2
    exact hc fun i hi j hj => ((hx i hi).symm.of_dvd (Nat.gcd_dvd_left _ _)).trans
      ((hx j hj).of_dvd (Nat.gcd_dvd_right _ _))

theorem measure (hn : ∀ i, 0 < n i) (s : Finset I) (a : I → ℕ) :
    volume n s a = ((area n s a).card : ℤ) := by
  let D := s.powerset.filter (·.Nonempty)
  rw [area_union, inclusion_exclusion_card_biUnion, volume, ← sum_coe_sort D]
  apply sum_congr rfl
  intro t _
  rw [intersection hn (mem_powerset.mp (mem_filter.mp t.property).1)]

end Frontier.Compact
