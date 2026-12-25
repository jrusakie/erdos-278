import Frontier.Compact.Evaluate
import Frontier.Compact.Generate

/-! A second optimizer. Its proof of the bound for all integer inputs is
independent of the table algorithm. -/
namespace Frontier.Compact
open Finset
variable {I : Type*}

def select (f : I → ℤ) (x y : I) := if f x < f y then y else x

theorem scan (f : I → ℤ) (l : List I) (x : I) :
    let z := l.foldl (select f) x
    z ∈ x::l ∧ ∀ y ∈ x::l, f y ≤ f z := by
  induction l generalizing x with
  | nil => simp
  | cons y l ih =>
    obtain ⟨hm,hb⟩ := ih (select f x y)
    have h₁ : select f x y = x ∨ select f x y = y := by unfold select; split <;> simp
    have h₂ : f x ≤ f (select f x y) ∧ f y ≤ f (select f x y) := by
      unfold select
      split <;> omega
    constructor
    · rcases List.mem_cons.mp hm with hm|hm
      · rw [List.foldl_cons,hm]
        rcases h₁ with h|h <;> simp [h]
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
    · intro a ha
      have hh := hb _ List.mem_cons_self
      rcases List.mem_cons.mp ha with rfl|ha'
      · exact h₂.1.trans hh
      rcases List.mem_cons.mp ha' with rfl|ha''
      · exact h₂.2.trans hh
      exact hb _ (List.mem_cons_of_mem _ ha'')

variable [Fintype I] {n : I → ℕ}

theorem count_volume (hn : ∀ i, 0 < n i) (a : I → ℕ) :
    volume n univ a = (count n (fun i => (a i : ℤ)) : ℤ) := by
  have hh := lift_complement n a
  rw [← clear_size,period] at hh
  have ht := total_area n univ a
  rw [measure hn]
  omega

theorem count_area (hn : ∀ i, 0 < n i) (a : I → ℤ) :
    count n a = (area n univ (reduce n a)).card := by
  have hh := tally_complement (reduce_iff hn a)
  rw [← clear_size,period] at hh
  have ht := total_area n univ (reduce n a)
  omega

variable [LinearOrder I]

def sparse (n : I → ℕ) : I → ℕ := (trials n).foldl (select (volume n univ)) (fun _ => 0)

def numerator (n : I → ℕ) := (volume n univ (sparse n)).toNat

theorem output_small (hn : ∀ i, 0 < n i) : small n (sparse n) = true := by
  have hh := (scan (volume n univ) (trials n) (fun _ => 0)).1
  rcases List.mem_cons.mp hh with h|h
  · rw [sparse,h,is_small]
    exact ⟨fun i => Nat.gcd_pos_of_pos_left _ (hn i),
      fun S => by simp only [zero_add,prod_const_one]; exact Nat.one_le_pow _ _ (by decide)⟩
  · exact (List.mem_filter.mp h).2

theorem sparse_count (hn : ∀ i, 0 < n i) :
    count n (fun i => (sparse n i : ℤ)) = numerator n := by
  rw [numerator,count_volume hn,Int.toNat_natCast]

theorem sparse_bound (hn : ∀ i, 0 < n i) (a : I → ℤ) : count n a ≤ numerator n := by
  obtain ⟨b,hb,hl⟩ := small_improves hn (reduce n a)
  have he := (scan (volume n univ) (trials n) (fun _ => 0)).2 b
    (List.mem_cons_of_mem _ (in_trials hb))
  change volume n univ b ≤ volume n univ (sparse n) at he
  rw [measure hn] at he
  rw [count_area hn,numerator]
  omega

theorem sparse_agrees (hn : ∀ i, 0 < n i) {T : Plan I} (ht : T.Valid) (hT : T.rows = univ) :
    numerator n = period n - holes n T := by
  obtain ⟨he,hL⟩ := certificate hn ht hT
  exact le_antisymm ((sparse_count hn).symm.le.trans (hL _)) (he ▸ sparse_bound hn (chosen n T))

end Frontier.Compact
