import Frontier.Glue.Visible
import Frontier.Difference.Table

/-! Conditional table evaluation. A global anchor a prescribes the
high class modulo w at every leaf. Only feasible cells enter the list. -/
namespace Frontier.Layered
open Finset
variable {I : Type*} [DecidableEq I]
variable {n w a c : I → ℕ} {d : ℕ} {s t : Finset I}

def Admits (w a c : I → ℕ) := ∀ i, c i ≡ a i [MOD w i]

def trial (n w a : I → ℕ) (i : I) (d z : ℕ) : Option (Entry I) :=
  if h : z ≡ a i [MOD d.gcd (w i)] then
    some ⟨unitVec (n i) d z, Function.update a i (Nat.chineseRemainder' h).val⟩
  else none

def leaves (n w a : I → ℕ) (i : I) (d : ℕ) :=
  (List.range d).filterMap (trial n w a i d)

theorem made (hn : ∀ i, 0 < n i) {i : I} (hd : d ∣ n i) {x : Entry I}
    (hx : x ∈ leaves n w a i d) :
    Admits w a x.lab ∧ x.vec = profile n {i} d x.lab := by
  obtain ⟨z,hz,hx⟩ := List.mem_filterMap.mp hx
  unfold trial at hx
  split at hx
  · rename_i h
    obtain rfl := Option.some.inj hx
    dsimp only
    constructor
    · intro j
      by_cases he : j = i
      · subst j
        rw [Function.update_self]
        exact (Nat.chineseRemainder' h).property.2
      · rw [Function.update_of_ne he]
    · have he : (Nat.chineseRemainder' h).val % d = z :=
        Eq.trans (Nat.chineseRemainder' h).property.1 (Nat.mod_eq_of_lt (List.mem_range.mp hz))
      rw [profile_one hn i hd,Function.update_self,he]
  · contradiction

theorem included (hn : ∀ i, 0 < n i) {i : I} (hd : d ∣ n i) (hc : Admits w a c) :
    ∃ x ∈ leaves n w a i d, x.vec = profile n {i} d c := by
  let z := c i % d
  have he : z ≡ a i [MOD d.gcd (w i)] :=
    ((Nat.mod_modEq _ _).of_dvd (Nat.gcd_dvd_left _ _)).trans
      ((hc i).of_dvd (Nat.gcd_dvd_right _ _))
  refine ⟨⟨unitVec (n i) d z, Function.update a i (Nat.chineseRemainder' he).val⟩,
    List.mem_filterMap.mpr ⟨z,List.mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_dvd_of_pos hd (hn i))),?_⟩,?_⟩
  · rw [trial,dite_eq_left he]
  · exact (profile_one hn i hd c).symm

end Frontier.Layered
