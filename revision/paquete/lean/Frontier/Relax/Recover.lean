import Frontier.Orbit.Action
import Frontier.Menu.Physical

/-! Any irredundant numerical generator is real if each of its
records can be replaced by real ones. Only replacements for the
requested record are needed to recover an actual placement. -/
namespace Frontier.Relax
open Finset Relabel Menu Orbit
open scoped Classical
noncomputable section
variable {I : Type*} {n : I → ℕ} {s t : Finset I} {d p q : ℕ}
variable {u v z : Vector} {U W A : Set Vector} {S : Finset Vector}

def Trim (d : ℕ) (u : Vector) := ∀ i, ¬i < d → u i = 0

theorem real_trim (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n s) (a : I → ℕ) :
    Trim d (profile n s d a) :=
  fun _ hz => project_out (Nat.pos_of_dvd_of_pos hd (span_pos hn s)) hz _

theorem realize (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n s) (hv : Trim d v)
    (a : I → ℕ) (he : Equivalent d v (profile n s d a)) :
    ∃ b, profile n s d b = v := by
  obtain ⟨f,hf,h⟩ := (motion_iff (Nat.pos_of_dvd_of_pos hd (span_pos hn s))).mp he
  obtain ⟨b,hb⟩ := Orbit.lift hn hd hf a
  refine ⟨b,?_⟩
  funext x
  by_cases hx : x < d
  · exact (hb x hx).trans (h x hx)
  exact (real_trim hn hd b x hx).trans (hv x hx).symm

theorem retrieve (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n s)
    (hs : Generates d U (universeOf n s d)) (hi : Needed d U v)
    (hw : W ⊆ universeOf n s d) (hg : PriceLe d W v) :
    ∃ w ∈ W, Equivalent d v w := by
  have hp := Nat.pos_of_dvd_of_pos hd (span_pos hn s)
  apply must (B := max (mass d v) (spanOf n s)) hp (le_max_left _ _) _ hi hg
  · exact fun z hz => hs z (hw hz)
  intro w h
  obtain ⟨a,rfl⟩ := hw h
  exact (profile_mass n s hp a).trans (le_max_right _ _)

theorem recognize (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n s)
    (hs : Generates d U (universeOf n s d)) (hi : Needed d U v)
    (hv : Trim d v) (hg : PriceLe d (universeOf n s d) v) :
    v ∈ universeOf n s d := by
  obtain ⟨w,⟨a,rfl⟩,he⟩ := retrieve hn hd hs hi (Set.Subset.refl _) hg
  exact realize hn hd hv a he

end
end Frontier.Relax
