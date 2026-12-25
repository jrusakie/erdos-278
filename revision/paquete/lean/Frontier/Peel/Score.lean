import Frontier.Peel.Uniform
import Frontier.Compact.Search

/-! Only the list made by the two column rules is scored, once
the prime-independent cofactor has been handled by distinct ranks. -/
namespace Frontier.Peel
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {n : I → ℕ}

def first (n : I → ℕ) : List (I → ℕ) → I → ℕ
  | [] => fun _ => 0
  | x::l => l.foldl (Compact.select (Compact.volume n univ)) x

def labels (n : I → ℕ) := fun i => first n (trials n) i % n i

def covered (n : I → ℕ) := (Compact.volume n univ (first n (trials n))).toNat

theorem reduced (hn : ∀ i, 0 < n i) (i : I) : labels n i < n i := Nat.mod_lt _ (hn _)

theorem wins (hn : ∀ i, 0 < n i) :
    first n (trials n) ∈ trials n ∧
    ∀ a ∈ trials n, Compact.volume n univ a ≤ Compact.volume n univ (first n (trials n)) := by
  obtain ⟨b,hb,_⟩ := trials_cover hn (fun _ => 0)
  cases eq : trials n with
  | nil => rw [eq] at hb; exact (List.not_mem_nil hb).elim
  | cons x l => exact Compact.scan _ l x

theorem exact_count (hn : ∀ i, 0 < n i) :
    count n (fun i => (labels n i : ℤ)) = covered n := by
  let a := first n (trials n)
  have he : Compact.area n univ (labels n) = Compact.area n univ a := by
    ext x
    simp only [Compact.in_area,labels,Nat.ModEq,Nat.mod_mod,a]
  have hh := Compact.count_volume hn (labels n)
  rw [Compact.measure hn,he] at hh
  rw [covered,Compact.measure hn]
  change count n (fun i => (labels n i : ℤ)) = ((Compact.area n univ a).card : ℤ).toNat
  rw [hh,Int.toNat_natCast]

theorem universal (hn : ∀ i, 0 < n i) (a : I → ℤ) :
    count n a ≤ covered n := by
  obtain ⟨b,hb,he⟩ := trials_cover hn (reduce n a)
  have h := Compact.transfer hn he
  have hw := (wins hn).2 b hb
  rw [Compact.measure hn] at hw
  rw [Compact.count_area hn,covered]
  omega

end
end Frontier.Peel
