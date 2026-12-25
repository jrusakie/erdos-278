import Frontier.Paths.Probe

/-! Count assignments with one reduced label per row. Pins in a
finite box are interpreted modulo the corresponding row modulus. -/
namespace Frontier.Paths
open Finset Peel Conflict
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c x y : I → ℕ} {S T U V W : Finset I}
variable {E F H K : Edges I} {i j k u v : I} {d e f : ℕ}

abbrev Box (n : I → ℕ) := (i : I) → Fin (n i)

def val (z : Box n) (i : I) := (z i).val

def clip (hn : ∀ i, 0 < n i) (x : I → ℕ) : Box n :=
  fun i => ⟨x i % n i,Nat.mod_lt _ (hn i)⟩

def Pinned (S : Finset I) (a : I → ℕ) (z : Box n) :=
  ∀ i ∈ S, val z i ≡ a i [MOD n i]

def reset (S : Finset I) (a : I → ℕ) (z : Box n) (i : I) :=
  if i ∈ S then a i else val z i

theorem clip_mod (hn : ∀ i, 0 < n i) (x : I → ℕ) (i : I) :
    val (clip hn x) i ≡ x i [MOD n i] := Nat.mod_modEq _ _

theorem Fixed.pin (hn : ∀ i, 0 < n i) (h : Fixed S a x) :
    Pinned S a (clip hn x) := fun i hi => (h i hi) ▸ clip_mod hn x i

theorem reset_fixed (S : Finset I) (a : I → ℕ) (z : Box n) :
    Fixed S a (reset S a z) := fun _ hi => ite_eq_left hi

variable [Fintype I]

def solutions (n : I → ℕ) (S : Finset I) (a : I → ℕ) (F K : Edges I) :=
  (univ : Finset (Box n)).filter fun z =>
    Pinned S a z ∧ F ⊆ graph n (val z) ∧ ∀ e ∈ K, e ∉ graph n (val z)

theorem mem_solutions {z : Box n} :
    z ∈ solutions n S a F K ↔
      Pinned S a z ∧ F ⊆ graph n (val z) ∧ ∀ e ∈ K, e ∉ graph n (val z) := by
  simp only [solutions,mem_filter,mem_univ,true_and]

theorem Pinned.graph_eq {z : Box n} (h : Pinned S a z) :
    graph n (reset S a z) = graph n (val z) := by
  apply Conflict.same
  intro i
  rw [reset]
  split
  next hi => exact (h i hi).symm
  exact Nat.ModEq.refl _

theorem mem_positive {z : Box n} :
    z ∈ solutions n S a F ∅ ↔ Pinned S a z ∧ F ⊆ graph n (val z) := by simp [mem_solutions]

theorem live (hn : ∀ i, 0 < n i) :
    (solutions n S a F ∅).Nonempty ↔ ∃ x, Fixed S a x ∧ F ⊆ graph n x := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨ha,hg⟩ := mem_positive.mp hz
    exact ⟨_,reset_fixed _ _ z,by rwa [ha.graph_eq]⟩
  rintro ⟨x,hx,he⟩
  exact ⟨_,mem_positive.mpr ⟨hx.pin hn,by rwa [Conflict.same (clip_mod hn x)]⟩⟩

end
end Frontier.Paths
