import Frontier.Backtrack.Build
import Frontier.Maximum

/-! Any remaining root record is a global optimum. Its value is
computed from the menus, independently of the unpruned witnesses. -/
namespace Frontier.Backtrack
open Finset Rays
open scoped Classical
noncomputable section
variable {p q d e : ℕ} {u v z f : Vector} {I : Type*} {n a b : I → ℕ} {s t : Finset I}
open Menu
variable {L R : Finset Vector} [DecidableEq I] {l r : Plan I}
variable {T : Plan I}

def entry (n : I → ℕ) (T : Plan I) := pick (numeric n T 1) (fun _ => 0)
def cost (n : I → ℕ) (T : Plan I) := entry n T 0
def witness (n : I → ℕ) (T : Plan I) := build n T 1 (entry n T)

theorem scalar (hn : ∀ i, 0 < n i) (ht : T.Valid) (a : I → ℕ) :
    ∃ x ∈ numeric n T 1, x 0 ≤ profile n T.rows 1 a 0 :=
  ((solve hn ht (one_dvd _)).2.1 _ ⟨a,rfl⟩).scalar

theorem member (hn : ∀ i, 0 < n i) (ht : T.Valid) : entry n T ∈ numeric n T 1 := by
  obtain ⟨x,hx,_⟩ := scalar hn ht (fun _ => 0)
  exact picked ⟨x,hx⟩ _

theorem best (hn : ∀ i, 0 < n i) (ht : T.Valid) (hz : z ∈ numeric n T 1)
    (a : I → ℕ) : z 0 ≤ profile n T.rows 1 a 0 := by
  obtain ⟨x,hx,h⟩ := scalar hn ht a
  by_contra! hh
  have he : x 0 < z 0 := h.trans_lt hh
  apply (solve hn ht (one_dvd _)).2.2 z hz
  have hm : x ∈ ((↑(numeric n T 1) : Set Vector) \ {z}) :=
    ⟨hx,fun h => he.ne (congrFun (show x = z from h) 0)⟩
  exact Menu.sufficient hm fun i hi => by rw [show i = 0 by omega]; exact he.le

theorem optimal (hn : ∀ i, 0 < n i) (ht : T.Valid) :
    profile n T.rows 1 (witness n T) 0 = cost n T ∧
    ∀ a, cost n T ≤ profile n T.rows 1 a 0 := by
  have hm := member hn ht
  exact ⟨congrFun (construct hn ht (one_dvd _) hm) _, best hn ht hm⟩

theorem crosscheck (hn : ∀ i, 0 < n i) (ht : T.Valid) : cost n T = holes n T := by
  have h := optimal hn ht
  have g := root_optimal hn T ht
  exact le_antisymm ((h.2 _).trans_eq g.1) ((g.2 _).trans_eq h.1)

end
end Frontier.Backtrack
