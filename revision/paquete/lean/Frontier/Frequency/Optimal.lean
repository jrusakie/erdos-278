import Frontier.Frequency.Build
import Frontier.Maximum

/-! A scalar answer and reconstructible labels from the law calculation. -/
namespace Frontier.Frequency
open Finset Menu Rays Tariff Separation
open scoped Classical
noncomputable section
variable {d e f p q D : ℕ} {u v z : Vector} {L R S : Finset Vector}
variable {I : Type*} {n a b : I → ℕ} {s t : Finset I}
variable [DecidableEq I] {T : Plan I}

def root (n : I → ℕ) (T : Plan I) := Backtrack.pick (compute n T 1) (fun _ => 0)
def cost (n : I → ℕ) (T : Plan I) := root n T 0
def witness (n : I → ℕ) (T : Plan I) := build n T 1 (root n T)

theorem scalar (hn : ∀ i, 0 < n i) (ht : T.Valid) (a : I → ℕ) :
    ∃ x ∈ compute n T 1, x 0 ≤ profile n T.rows 1 a 0 :=
  ((Frequency.solve hn ht (one_dvd _)).2.1 _ ⟨a,rfl⟩).scalar

theorem root_mem (hn : ∀ i, 0 < n i) (ht : T.Valid) : root n T ∈ compute n T 1 := by
  obtain ⟨x,hx,_⟩ := scalar hn ht (fun _ => 0)
  exact Backtrack.picked ⟨x,hx⟩ _

theorem best (hn : ∀ i, 0 < n i) (ht : T.Valid) (hz : z ∈ compute n T 1)
    (a : I → ℕ) : z 0 ≤ profile n T.rows 1 a 0 := by
  obtain ⟨x,hx,h⟩ := scalar hn ht a
  by_contra! hh
  have he : x 0 < z 0 := h.trans_lt hh
  apply (Frequency.solve hn ht (one_dvd _)).2.2 z hz
  have hm : x ∈ ((↑(compute n T 1) : Set Vector) \ {z}) :=
    ⟨hx,fun h => he.ne (congrFun (show x = z from h) 0)⟩
  exact Menu.sufficient hm fun i hi => by rw [show i = 0 by omega]; exact he.le

theorem optimal (hn : ∀ i, 0 < n i) (ht : T.Valid) :
    profile n T.rows 1 (witness n T) 0 = cost n T ∧
    ∀ a, cost n T ≤ profile n T.rows 1 a 0 := by
  have hm := root_mem hn ht
  exact ⟨congrFun (construct hn ht (one_dvd _) hm) _, best hn ht hm⟩

theorem crosscheck (hn : ∀ i, 0 < n i) (ht : T.Valid) : cost n T = holes n T := by
  have h := optimal hn ht
  have g := root_optimal hn T ht
  exact le_antisymm ((h.2 _).trans_eq g.1) ((g.2 _).trans_eq h.1)

end
end Frontier.Frequency
