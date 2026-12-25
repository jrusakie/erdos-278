import Frontier.Rays.Screen

/-! A single serial deletion sweep. Indispensability persists as
other entries are removed. Deleting all eligible entries at once
would not be justified by this argument. -/
namespace Frontier.Rays
open Finset
open scoped Classical
noncomputable section
open Separation Menu
variable {d e p q D : ℕ} {u v z : Vector} {U W : Set Vector} {L R : Finset Vector}
variable {S : Finset Vector}

def filterOne (d : ℕ) (u : Vector) (S : Finset Vector) :=
  if screen d (S.erase u) u then S.erase u else S

def sweep (d : ℕ) : List Vector → Finset Vector → Finset Vector
  | [], S => S
  | u :: l, S => sweep d l (filterOne d u S)

def thin (d : ℕ) (S : Finset Vector) := sweep d S.toList S

theorem single (hd : 0 < d) (u : Vector) (h : Generates d (↑S) U) :
    filterOne d u S ⊆ S ∧ Generates d (↑(filterOne d u S)) U ∧
    (u ∈ filterOne d u S → Needed d (↑(filterOne d u S)) u) := by
  have he : (↑(S.erase u) : Set Vector) = (↑S : Set Vector) \ {u} := by
    ext x; simp [and_comm]
  unfold filterOne
  split
  · next ht =>
      rw [test hd,he] at ht
      exact ⟨erase_subset _ _,Menu.drop h (not_not.mpr ht),fun hh => (notMem_erase _ _ hh).elim⟩
  next ht =>
    rw [test hd,he] at ht
    exact ⟨Subset.rfl,h,fun _ => ht⟩

theorem persist (h : Needed d U u) (k : W ⊆ U) : Needed d W u := by
  intro ht
  apply h
  exact ht.trans fun _ hz => PriceLe.refl ⟨k hz.1,hz.2⟩

theorem swept (hd : 0 < d) (l : List Vector) (h : Generates d (↑S) U) :
    sweep d l S ⊆ S ∧ Generates d (↑(sweep d l S)) U ∧
    ∀ x ∈ sweep d l S, x ∈ l → Needed d (↑(sweep d l S)) x := by
  induction l generalizing S with
  | nil => exact ⟨Subset.rfl,h,by simp⟩
  | cons u l ih =>
    obtain ⟨h₁,h₂,h₃⟩ := single hd u h
    obtain ⟨ha,hb,hc⟩ := ih h₂
    rw [sweep]
    refine ⟨ha.trans h₁,hb,?_⟩
    intro x hx hm
    rcases List.mem_cons.mp hm with rfl|he
    · exact persist (h₃ (ha hx)) (fun _ hz => ha hz)
    exact hc x hx he

theorem deletion (hd : 0 < d) (S : Finset Vector) : Basis d (↑S) (thin d S) := by
  obtain ⟨h₁,h₂,h₃⟩ := swept hd S.toList (S:=S) (U:=↑S) (fun _ hx => PriceLe.refl hx)
  exact ⟨fun _ h => h₁ h,h₂,fun x hx => h₃ _ hx (mem_toList.mpr (h₁ hx))⟩

end
end Frontier.Rays
