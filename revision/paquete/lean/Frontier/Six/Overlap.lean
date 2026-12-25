import Frontier.Six.Only

/-! The exact price of the first collision in a period, and its
equality criterion, for arbitrary positive moduli. -/
namespace Frontier.Six
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {m : ℕ} {n a b x y : I → ℕ}
variable {S T U V : Finset I} {i j u v : I} {B : Finset (Finset I)} {C : List (I → ℕ)}
open Compact

def pair (n : I → ℕ) (i j : I) := (n i).lcm (n j)

theorem divisor (n : I → ℕ) (i j : I) : pair n i j ∣ period n :=
  Nat.lcm_dvd (dvd_lcm (mem_univ i)) (dvd_lcm (mem_univ j))

theorem overlap (hn : ∀ i, 0 < n i) (hm : Meets n a i j) :
    (mark n univ a i ∩ mark n univ a j).card = period n / pair n i j := by
  let S : Finset I := {i,j}
  have hs : S.Nonempty := ⟨i,mem_insert_self _ _⟩
  have he : S.inf' hs (mark n univ a) = mark n univ a i ∩ mark n univ a j := by
    ext z
    simp [S]
  have hp : spanOf n S = pair n i j := by
    rw [show S = {i} ∪ {j} by simp [S],span_union,span_one,span_one]
    rfl
  have hh : ∀ u ∈ S, ∀ v ∈ S, a u ≡ a v [MOD (n u).gcd (n v)] := by
    simp only [S,mem_insert,mem_singleton]
    rintro u (rfl|rfl) v (rfl|rfl)
    · exact Nat.ModEq.refl _
    · exact hm
    · rw [Nat.gcd_comm]; exact Nat.ModEq.symm hm
    exact Nat.ModEq.refl _
  rw [← he,intersection hn (subset_univ _) hs,term,ite_eq_left hh,hp]
  rfl

theorem cost (hn : ∀ i, 0 < n i) (he : i ≠ j) (hm : Meets n a i j) :
    (area n univ a).card + period n / pair n i j ≤ ∑ u, period n / n u ∧
    ((area n univ a).card + period n / pair n i j = ∑ u, period n / n u ↔ Only n a i j) := by
  have hh := forced_cost he (mark n univ a)
  rw [overlap hn hm,lone hn he,← area_union] at hh
  simpa only [Peel.mark_count hn (mem_univ _),period] using hh

end
end Frontier.Six
