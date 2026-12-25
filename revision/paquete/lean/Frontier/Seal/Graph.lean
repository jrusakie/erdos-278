import Frontier.Seal.Pattern
import Frontier.Compact.Monotone

/-! The selected meeting graph is unique, even though union
size is only weakly monotone on attainable graphs in general. -/
namespace Frontier.Seal
open Finset Orbit Menu
open scoped Classical
noncomputable section
variable {s t u : Finset ℕ} {a b c : Vector} {d k : ℕ}

def Link (s : Finset ℕ) (a b : Vector) :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ e, e ∣ Family.size i → e ∣ Family.size j →
    (a i ≡ a j [MOD e] ↔ b i ≡ b j [MOD e])

def Graph (s : Finset ℕ) (a b : Vector) :=
  ∀ i ∈ s, ∀ j ∈ s,
    (a i ≡ a j [MOD (Family.size i).gcd (Family.size j)] ↔
      b i ≡ b j [MOD (Family.size i).gcd (Family.size j)])

theorem common (hs : Private Family.size s d) {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s) (hn : i ≠ j) :
    (Family.size i).gcd (Family.size j) ∣ d := by
  have hh (i : ℕ) : Family.size i ∣ d * rest Family.size d i := by
    unfold rest
    rw [← Nat.mul_div_assoc d (Nat.gcd_dvd_left _ _),mul_comm d,← Nat.lcm_eq_mul_div]
    exact Nat.dvd_lcm_left _ _
  have hg := Nat.dvd_gcd ((Nat.gcd_dvd_left (Family.size i) (Family.size j)).trans (hh i))
    ((Nat.gcd_dvd_right _ _).trans (hh j))
  rwa [Nat.gcd_mul_left,(hs.sep _ hi _ hj hn).gcd_eq_one,mul_one] at hg

theorem same_link (hs : Private Family.size s d) (he : Same (low d) s a b) : Link s a b := by
  intro i hi j hj e h₁ h₂
  by_cases hn : i = j
  · subst j; exact iff_of_true (Nat.ModEq.refl _) (Nat.ModEq.refl _)
  have hl := (Nat.dvd_gcd h₁ h₂).trans (common hs hi hj hn)
  exact he i hi j hj e (Nat.dvd_gcd h₁ hl) (Nat.dvd_gcd h₂ hl)

theorem Link.graph (he : Link s a b) : Graph s a b :=
  fun i hi j hj => he i hi j hj _ (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

theorem Graph.best (ha : Best s a) (he : Graph s a b) : Best s b := by
  have hh : Compact.Nested Family.size s b a := fun i hi j hj => (he i hi j hj).mpr
  exact fun c => (Compact.monotone Family.positive hh).trans (ha c)

def Unique (s : Finset ℕ) (a : Vector) :=
  ∀ b, (Best s b ↔ Graph s a b) ∧ (Best s b ↔ Link s a b)

theorem strong (hs : Private Family.size s d) (a : Vector) (k : ℕ) :
    ∃ t b, Extra s t d k ∧ (∀ i ∈ s, b i = a i) ∧ Unique (s ∪ t) b := by
  obtain ⟨t,b,hh,he,hb,hg⟩ := Seal.extend hs a k
  refine ⟨t,b,hh,he,?_⟩
  intro c
  have hw (hc : Best (s ∪ t) c) : Link (s ∪ t) b c := same_link (hh.merge hs) ((hg c).mp hc)
  exact ⟨⟨fun h => (hw h).graph,fun h => h.best hb⟩,⟨hw,fun h => h.graph.best hb⟩⟩

end
end Frontier.Seal
