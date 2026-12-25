import Frontier.Difference.Back

/-! A decision with witnesses. No factoring or listing of cycles.
A tabulating implementation stores the current difference matrix and
the eliminated rows for reverse substitution. -/
namespace Frontier.Difference
open Glue
variable {V : Type*}
variable [DecidableEq V]

def replies (W : System V) (k : V) (f : V → ℕ) (i : V) :=
  request (W k i) (f i)

def solve : List V → System V → Option (V → ℕ)
  | [],_ => some (fun _ => 0)
  | k::l,W =>
    if checkLoop (W k k) then
      (solve l (reduce W k)).bind fun f =>
        (merge l (replies W k f)).map fun p => Function.update f k p.offset
    else none

def Correct (W : System V) (l : List V) (ans : Option (V → ℕ)) :=
  match ans with
  | none => ∀ f, ¬ Subsystem W l f
  | some f => Subsystem W l f

variable {l : List V} {W : System V} {k : V} {f : V → ℕ}

theorem restore (h : Subsystem (reduce W k) l f) :
    ∃ p, merge l (replies W k f) = some p := by
  apply common
  intro i hi j hj
  obtain ⟨z,hx,hy⟩ := ((reduction _ _ _ _ _ _).mp (h i hi j hj)).2
  exact ⟨z,(asks _ _ _).mpr hx,(asks _ _ _).mpr hy⟩

theorem insert (hw : Mirrors W) (hk : k ∉ l) (hc : checkLoop (W k k) = true)
    (h : Subsystem (reduce W k) l f) {p : Link} (hp : merge l (replies W k f) = some p) :
    Subsystem W (k :: l) (Function.update f k p.offset) := by
  have ha (i : V) (hi : i ∈ l) : Function.update f k p.offset i = f i :=
    Function.update_of_ne (show i ≠ k by rintro rfl; contradiction) _ _
  have hb (i : V) (hi : i ∈ l) : Allows (W k i) p.offset (f i) :=
    (asks _ _ _).mp (some_value hp i hi)
  rw [Subsystem,List.forall_mem_cons]
  simp only [List.forall_mem_cons,Function.update_self]
  refine ⟨⟨(loop_iff _ _).mp hc,fun i hi => ?_⟩,fun i hi => ⟨?_,fun j hj => ?_⟩⟩
  · rw [ha _ hi]
    exact hb _ hi
  · rw [ha _ hi]
    exact (hw k i _ _).mp (hb _ hi)
  · rw [ha _ hi,ha _ hj]
    exact ((reduction _ _ _ _ _ _).mp (h i hi j hj)).1

theorem correct (hl : l.Nodup) (hw : Mirrors W) : Correct W l (solve l W) := by
  induction l generalizing W with
  | nil => simp [solve,Correct,Subsystem]
  | cons k l ih =>
    obtain ⟨hk,hl⟩ := List.nodup_cons.mp hl
    have hh := ih hl (symmetric hw k)
    rw [solve]
    split
    · next hc =>
      cases he : solve l (reduce W k) with
      | none =>
        rw [he] at hh
        exact fun f h => hh f (contract h).2
      | some f =>
        rw [he] at hh
        obtain ⟨p,hp⟩ := restore (show Subsystem (reduce W k) l f from hh)
        simp only [Option.bind_some,hp,Option.map_some]
        exact insert hw hk hc hh hp
    · next hc =>
      exact fun _ h => hc (contract h).1

theorem success (hl : l.Nodup) (hw : Mirrors W) :
    (solve l W).isSome = true ↔ ∃ f, Subsystem W l f := by
  have h := correct hl hw
  cases he : solve l W with
  | none =>
    rw [he] at h
    exact ⟨by simp,fun ⟨f,hf⟩ => (h f hf).elim⟩
  | some f =>
    rw [he] at h
    exact ⟨fun _ => ⟨f,h⟩,fun _ => rfl⟩

end Frontier.Difference
