import Frontier.Frequency.Forms
import Frontier.Backtrack.Permute

/-! No label enters the selection of a solution. A rational linear
feasibility routine may instead give any point passing Checks. -/
namespace Frontier.Frequency
open Finset Menu Rays Tariff Separation
open scoped Classical
noncomputable section
variable {d e f p q D : ℕ} {u v z : Vector} {L R S : Finset Vector}
variable {I : Type*} {n a b : I → ℕ} {s t : Finset I}
def list (e : ℕ) (L : Finset Vector) := (univ : Finset (Constraint e L)).toList
def system (e : ℕ) (L : Finset Vector) := steps row (list e L) (axes (Coord e L))
def solutions (e : ℕ) (L : Finset Vector) := (system e L).filter (fun x => 0 < x none)
def select (e : ℕ) (L : Finset Vector) := Backtrack.pick (solutions e L) (fun _ => 0)
def prepare (e : ℕ) (L : Finset Vector) := data (select e L)

theorem found {x : Input e L} (h : Checks (data x) (coeff x)) : (solutions e L).Nonempty := by
  obtain ⟨hp,he⟩ := (encoded x).mp h
  have hh : Models x (system e L) :=
    passes form_row (origin x) (list e L) (fun l _ => he l)
  have hc : Rate (fun _ : Input e L => 0) := fun _ _ _ _ => by simp
  have hd : Rate (fun v : Input e L => v none) := fun _ _ _ _ => rfl
  obtain ⟨v,hv,hm,_⟩ := ratio (c:=0) hh hc hd hp (by simp)
  exact ⟨v,mem_filter.mpr ⟨hv,hm⟩⟩

theorem solved (hn : ∀ i, 0 < n i) (hd : e ∣ spanOf n s)
    (hl : Basis e (universeOf n s e) L) :
    Checks (prepare e L) (coeff (select e L)) := by
  obtain ⟨A,r,h⟩ := possible hn hd hl
  have hh := found (x:=assign A r) (by rwa [(assigned A r).1,(assigned A r).2])
  obtain ⟨hx,hp⟩ := mem_filter.mp (Backtrack.picked hh (fun _ => 0))
  apply (encoded _).mpr
  exact ⟨hp,fun l => obeys form_row (list e L) hx l (mem_toList.mpr (mem_univ _))⟩

theorem ready (hn : ∀ i, 0 < n i) (hd : e ∣ spanOf n s)
    (hl : Basis e (universeOf n s e) L) : Valid (prepare e L) := by
  refine valid (Nat.pos_of_dvd_of_pos hd (span_pos hn _)) ?_ (solved hn hd hl)
  intro x hx
  obtain ⟨a,rfl⟩ := hl.1 hx
  exact Relax.real_trim hn hd a

end
end Frontier.Frequency
