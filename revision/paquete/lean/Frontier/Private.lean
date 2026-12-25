import Frontier.OneHole

/-! Any one-hole seed admits a closed extension formula provided
different new rows have no overlap outside the seed period. -/
namespace Frontier
open Finset
variable {I : Type*} [DecidableEq I] {n : I → ℕ} {s t : Finset I} {d k : ℕ}

theorem gcd_union_cap (hn : ∀ i, 0 < n i) {r : ℕ}
    (hs : (spanOf n s).gcd r ∣ d) (ht : ∀ j ∈ t, (n j).gcd r ∣ d) :
    (spanOf n (s ∪ t)).gcd r ∣ d := by
  induction t using Finset.induction_on with
  | empty => simpa
  | @insert j t _ ih =>
    have hh := ih (fun i hi => ht i (mem_insert_of_mem hi))
    have hj := ht j (mem_insert_self _ _)
    rw [show s ∪ insert j t = (s ∪ t) ∪ {j} by ext; simp,span_union,span_one]
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p b hp h
    have hr := h.trans (Nat.gcd_dvd_right _ _)
    rcases prime_pow_lcm (span_pos hn _) (hn _) hp (h.trans (Nat.gcd_dvd_left _ _)) with hl|hl
    · exact (Nat.dvd_gcd hl hr).trans hh
    · exact (Nat.dvd_gcd hl hr).trans hj

theorem Concentrated.append_many (h : Concentrated n s d k)
    (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hc : ∀ i ∈ t, (spanOf n s).gcd (n i) ∣ d)
    (ht : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → (n i).gcd (n j) ∣ d) :
    Concentrated n (s ∪ t) d (k * ∏ i ∈ t, (n i / d.gcd (n i) - 1)) := by
  induction t using Finset.induction_on with
  | empty => simpa using h
  | @insert i t hi ih =>
    have h₀ : i ∉ s := fun hs => disjoint_left.mp hst hs (mem_insert_self _ _)
    have h₁ : i ∉ s ∪ t := by simp [h₀,hi]
    have h₂ : Disjoint s t := disjoint_left.mpr
      fun _ hs hj => disjoint_left.mp hst hs (mem_insert_of_mem hj)
    have hp := ih h₂ (fun j hj => hc j (mem_insert_of_mem hj))
      (fun j hj l hl => ht j (mem_insert_of_mem hj) l (mem_insert_of_mem hl))
    have hg : (spanOf n (s ∪ t)).gcd (n i) ∣ d := gcd_union_cap hn
      (hc i (mem_insert_self _ _)) (fun j hj =>
        ht j (mem_insert_of_mem hj) i (mem_insert_self _ _) (fun he => hi (he ▸ hj)))
    have he : (spanOf n (s ∪ t)).gcd (n i) = d.gcd (n i) :=
      Nat.dvd_antisymm (Nat.dvd_gcd hg (Nat.gcd_dvd_right _ _))
        (Nat.gcd_dvd_gcd_of_dvd_left _ hp.divides)
    have hm := hp.extend hn i h₁ hg
    rw [he,Nat.mul_assoc,Nat.mul_comm _ (n i / d.gcd (n i) - 1)] at hm
    rw [prod_insert hi,show s ∪ insert i t = (s ∪ t) ∪ {i} by ext; simp]
    exact hm

theorem one_hole_extension (hn : ∀ i, 0 < n i) (h : MinimumHoles n s 1)
    (hst : Disjoint s t)
    (ht : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → (n i).gcd (n j) ∣ spanOf n s)
    (T : Plan I) (hv : T.Valid) (he : T.rows = s ∪ t) :
    holes n T = ∏ i ∈ t, (n i / (spanOf n s).gcd (n i) - 1) ∧
    (table n T (spanOf n s)).length ≤ spanOf n s := by
  have hh := (h.one hn).append_many hn hst (fun _ _ => Nat.gcd_dvd_left _ _) ht
  rw [one_mul,← he] at hh
  exact ⟨hh.optimum hn hv,hh.width hn hv⟩

end Frontier
