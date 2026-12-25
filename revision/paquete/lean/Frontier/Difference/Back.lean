import Frontier.Difference.Pivot

/-! Reconstruction uses the same merge operation as elimination.
A single CRT choice has to meet all incidences of the pivot. -/
namespace Frontier.Difference
open Glue
variable {V : Type*}

def request (r : Rule) (y : ℕ) : Rule :=
  (flip r).map fun p => ⟨p.period,y+p.offset,p.pos⟩

theorem asks (r : Rule) (y z : ℕ) :
    Allows (request r y) 0 z ↔ Allows r z y := by
  rw [← turn r y,request]
  cases flip r <;> simp [Allows]

def merge : List V → (V → Rule) → Rule
  | [],_ => whole
  | i::l,g => meet (g i) (merge l g)

theorem merged (l : List V) (g : V → Rule) (z : ℕ) :
    Allows (merge l g) 0 z ↔ ∀ i ∈ l, Allows (g i) 0 z := by
  induction l with
  | nil => simp [merge,any]
  | cons i l ih => rw [merge,both,ih,List.forall_mem_cons]

theorem some_value {p : Link} {l : List V} {g : V → Rule} (h : merge l g = some p) :
    ∀ i ∈ l, Allows (g i) 0 p.offset := by
  apply (merged _ _ _).mp
  rw [h,Allows,zero_add]

def data (r : Rule) := r.getD ⟨1,0,by decide⟩

theorem read {r : Rule} {z : ℕ} (h : Allows r 0 z) :
    (data r).offset ≡ z [MOD (data r).period] := by
  cases r with
  | none => exact False.elim h
  | some p => simpa [Allows,data] using h

theorem recover {r : Rule} {z : ℕ} (h : (data r).offset ≡ z [MOD (data r).period])
    (hu : ∃ v, Allows r 0 v) : Allows r 0 z := by
  cases r with
  | none => obtain ⟨v,hv⟩ := hu; exact False.elim hv
  | some p => simpa [Allows,data] using h

theorem common [DecidableEq V] {l : List V} {g : V → Rule}
    (h : ∀ i ∈ l, ∀ j ∈ l, ∃ z, Allows (g i) 0 z ∧ Allows (g j) 0 z) :
    ∃ p, merge l g = some p := by
  let m := fun i => (data (g i)).period
  let a := fun i => (data (g i)).offset
  have hc : ∀ i ∈ l.toFinset, ∀ j ∈ l.toFinset, a i ≡ a j [MOD (m i).gcd (m j)] := by
    intro i hi j hj
    obtain ⟨z,hx,hy⟩ := h _ (List.mem_toFinset.mp hi) _ (List.mem_toFinset.mp hj)
    exact ((read hx).of_dvd (Nat.gcd_dvd_left _ _)).trans
      ((read hy).symm.of_dvd (Nat.gcd_dvd_right _ _))
  obtain ⟨z,hz⟩ := Compact.simultaneous (n := m) (b := a)
    (fun i => (data (g i)).pos) hc
  have hu : Allows (merge l g) 0 z := by
    apply (merged _ _ _).mpr
    intro i hi
    obtain ⟨v,hv,_⟩ := h i hi i hi
    exact recover (hz i (List.mem_toFinset.mpr hi)).symm ⟨v,hv⟩
  cases he : merge l g with
  | none => rw [he] at hu; exact False.elim hu
  | some p => exact ⟨p,rfl⟩

end Frontier.Difference
