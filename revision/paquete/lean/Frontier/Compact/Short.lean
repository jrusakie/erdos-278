import Frontier.Compact.Monotone
import Frontier.Compact.Edges
import Frontier.Maximum

/-! Compact witnesses for arbitrary moduli, with a bound on every subset. -/
namespace Frontier.Compact
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] [LinearOrder I] {n : I → ℕ} {s : Finset I}

def Admissible (n : I → ℕ) (s : Finset I) (a : I → ℕ) :=
  (∀ i ∈ s, a i < cap n s i) ∧ Cheap (pairs n s) a

theorem short (hn : ∀ i, 0 < n i) (s : Finset I) (a : I → ℕ) :
    ∃ b, Admissible n s b ∧ Cheap (apart n s a) b ∧
      (clear n s b).card ≤ (clear n s a).card := by
  obtain ⟨b,hb,hc,hd,he⟩ := shrink hn s a
  exact ⟨b,⟨fun i _ => hc i,he⟩,hd,monotone hn hb⟩

theorem optimal (hn : ∀ i, 0 < n i) (T : Plan I) (ht : T.Valid) :
    ∃ b, Admissible n T.rows b ∧ (clear n T.rows b).card = holes n T := by
  obtain ⟨b,hb,_,h⟩ := short hn T.rows (witness n T)
  obtain ⟨he,hL⟩ := root_optimal hn T ht
  rw [clear_size,clear_size,he] at h
  exact ⟨b,hb,by rw [clear_size]; exact le_antisymm h (hL _)⟩

theorem all_optimal (hn : ∀ i, 0 < n i) (T : Plan I) (ht : T.Valid) (hT : T.rows = univ) :
    ∃ b, Admissible n univ b ∧ (clear n univ b).card = holes n T := by
  have hh := optimal hn T ht
  rwa [hT] at hh

omit [LinearOrder I] in
theorem realize [DecidableEq I] (hn : ∀ i, 0 < n i) {T : Plan I} {b : I → ℕ}
    (he : (clear n univ b).card = holes n T) :
    CongruenceCovering.HasNatDensity {x : ℕ | CongruenceCovering.Covered n (fun i => (b i : ℤ)) x} (value n T) := by
  have hh := lift_complement n b
  rw [← clear_size,he] at hh
  rw [value,← Nat.eq_sub_of_add_eq hh]
  exact limits hn _

omit [Fintype I] [LinearOrder I] in
theorem whole (D : Finset (I × I)) {a : I → ℕ} (h : Cheap D a) (s : Finset I) :
    (∏ i ∈ s, (a i+1)) ≤ 2^D.card :=
  (h s).trans (Nat.pow_le_pow_right (by decide)
    (card_le_card (show incident D s ⊆ D from fun _ he => (in_incident.mp he).1)))

end
end Frontier.Compact

namespace Erdos278
open CongruenceCovering Frontier Frontier.Compact Finset

theorem short_witness (A : Finset ℕ) (hA : ∀ p ∈ A, 0 < p) :
    let n := fun i : ↥A => i.val
    ∃ b : ↥A → ℕ, Admissible n univ b ∧
      (∏ i, (b i+1)) ≤ 2^(pairs n univ).card ∧
      HasNatDensity {x : ℕ | Covered n (fun i => (b i : ℤ)) x} (erdos_278.parts.i.answer A) := by
  let n := fun i : ↥A => i.val
  have hn : ∀ i, 0 < n i := fun i => hA i.val i.property
  obtain ⟨b,hb,he⟩ := all_optimal hn _ (canonical_valid A) (canonical_rows A)
  exact ⟨b,hb,whole _ hb.2 univ,realize hn he⟩

end Erdos278
