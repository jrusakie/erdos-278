import Frontier.Private

/-! Specializations and an infinite family with a small table.
The combinatorial counts of meeting graphs are separate paper arguments. -/
namespace Frontier
open Finset
variable {I : Type*} [DecidableEq I] {n : I → ℕ} {s t : Finset I}

omit [DecidableEq I] in
theorem empty_holes (n : I → ℕ) : MinimumHoles n ∅ 1 := by
  have he (a : I → ℕ) : (clear n ∅ a).card = 1 := by
    rw [clear_size,profile_empty n a (one_dvd _)]; rfl
  exact ⟨fun a => (he a).ge,⟨fun _ => 0,he _⟩⟩

omit [DecidableEq I] in
theorem unit_present {i : I} (hi : i ∈ s) (h : n i = 1) (a : I → ℕ) :
    (clear n s a).card = 0 := by
  have he : clear n s a = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (mem_clear.mp hx).2 i hi (by rw [h]; exact Nat.modEq_one)
  rw [he,card_empty]

theorem coprime_count (hn : ∀ i, 0 < n i) (h : Nat.Coprime (spanOf n s) (spanOf n t))
    (a : I → ℕ) :
    (clear n (s ∪ t) a).card = (clear n s a).card * (clear n t a).card := by
  rw [clear_size,clear_size,clear_size,profile_merge hn s t (one_dvd _)]
  simp only [combine,middle,h.gcd_eq_one,Nat.lcm_one_right,Nat.gcd_one_right,
    project_same _ (by decide : 0 < 1), Nat.zero_mod]

theorem pairwise_count (hn : ∀ i, 0 < n i)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (n i) (n j)) (a : I → ℕ) :
    (clear n s a).card = ∏ i ∈ s, (n i - 1) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,clear_size,profile_empty n a (one_dvd _)]; rfl
  | @insert i s hi ih =>
    have hg : (spanOf n (∅ ∪ s)).gcd (n i) ∣ 1 := gcd_union_cap hn
      (by simp) (fun j hj => by
        rw [(h j (mem_insert_of_mem hj) i (mem_insert_self _ _)
          (fun he => hi (he ▸ hj))).gcd_eq_one])
    rw [empty_union,Nat.dvd_one] at hg
    have hc : Nat.Coprime (spanOf n s) (spanOf n {i}) := by rw [span_one]; exact hg
    have hs : (clear n {i} a).card = n i - 1 := by
      rw [clear_size,profile_one hn i (one_dvd _)]
      simp [unitVec,Nat.mod_one]
    rw [prod_insert hi,show insert i s = s ∪ {i} by simp, coprime_count hn hc,
      hs, ih (fun j hj k hk => h j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)),
      Nat.mul_comm]

namespace Family

def size (i : ℕ) := max 1 i

theorem positive (i : ℕ) : 0 < size i := (show 1 ≤ max 1 i from le_max_left 1 i)

def D (h : ℕ) := 6*2^h

def seed : ℕ → Finset ℕ
  | 0 => {2,3,6}
  | h+1 => seed h ∪ {D (h+1)}

theorem start :
    spanOf size (seed 0) = D 0 ∧ MinimumHoles size (seed 0) 1 := by
  have hh : ∀ a : ℕ → ℕ, (clear size {2,3} a).card = 2 := by
    intro a
    rw [pairwise_count positive]
    · decide +kernel
    · simp [size]; decide
  have hb : MinimumHoles size {2,3} 2 := ⟨fun a => (hh a).ge,⟨fun _ => 0,hh _⟩⟩
  have he : seed 0 = ({2,3} : Finset ℕ) ∪ {6} := by decide +kernel
  refine ⟨by decide +kernel,?_⟩
  rw [he]
  have h := hb.append positive 6 (by decide) (by decide +kernel)
  rwa [show size 6 / spanOf size {2,3} * 2 - 1 = 1 by decide +kernel] at h

theorem seed_theorem (h : ℕ) :
    spanOf size (seed h) = D h ∧ MinimumHoles size (seed h) 1 := by
  induction h with
  | zero => exact start
  | succ h ih =>
    have hp : 0 < D h := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
    have hd : D (h+1) = D h * 2 := by rw [D,D,pow_succ,Nat.mul_assoc]
    have hn : size (D (h+1)) = D h * 2 := by rw [hd,size,max_eq_right (by omega)]
    have hi : D (h+1) ∉ seed h := by
      intro hi
      have hh := Nat.le_of_dvd (span_pos positive (seed h))
        (show size (D (h+1)) ∣ spanOf size (seed h) from dvd_lcm hi)
      rw [ih.1, hn] at hh
      omega
    have he : spanOf size (seed h) ∣ size (D (h+1)) := by
      rw [ih.1,hn]
      exact Nat.dvd_mul_right _ _
    rw [seed]
    refine ⟨?_,?_⟩
    · rw [span_union,span_one,Nat.lcm_eq_right he,hn,hd]
    · have hh := ih.2.append positive _ hi he
      rwa [ih.1,hn,Nat.mul_div_cancel_left _ hp, Nat.mul_one] at hh

theorem separation (h : ℕ) (rows : Finset ℕ) (hs : Disjoint (seed h) rows)
    (ht : ∀ i ∈ rows, ∀ j ∈ rows, i ≠ j → (size i).gcd (size j) ∣ D h)
    (T : Plan ℕ) (hv : T.Valid) (he : T.rows = seed h ∪ rows) :
    holes size T = ∏ i ∈ rows, (size i / (D h).gcd (size i) - 1) ∧
    (table size T (D h)).length ≤ D h := by
  obtain ⟨hd,hb⟩ := seed_theorem h
  rw [← hd] at ht ⊢
  exact one_hole_extension positive hb hs ht T hv he

end Family
end Frontier
