import Frontier.Semantics
import Frontier.Prune
import Mathlib.Data.Finset.Sort

/-! A numeric tree evaluation. The tests use vector coordinates only. -/
namespace Frontier

inductive Plan (I : Type*) where
  | empty
  | one (i : I)
  | fork (l r : Plan I)

variable {I : Type*} [DecidableEq I]

namespace Plan

def rows : Plan I → Finset I
  | .empty => ∅
  | .one i => {i}
  | .fork l r => l.rows ∪ r.rows

def Valid : Plan I → Prop
  | .empty => True
  | .one _ => True
  | .fork l r => l.Valid ∧ r.Valid ∧ Disjoint l.rows r.rows

def ofList : List I → Plan I
  | [] => .empty
  | i :: is => .fork (.one i) (ofList is)

@[simp] theorem ofList_rows (l : List I) : (ofList l).rows = l.toFinset := by
  induction l with
  | nil => simp [ofList, rows]
  | cons i l ih => simp [ofList, rows, ih]

theorem ofList_valid (l : List I) (h : l.Nodup) : (ofList l).Valid := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp h
    exact ⟨trivial, ih hl, by simp [rows, hi]⟩

end Plan

/-- Materialise the bounded vector once instead of expanding a subtree on each access. -/
def remember (d : ℕ) (v : Vector) (a : I → ℕ) : Entry I :=
  let cache := Array.ofFn (fun j : Fin d => v j.val)
  ⟨fun z => if h : z < d then cache[z]'(by simpa [cache] using h) else 0, a⟩

omit [DecidableEq I] in
theorem remember_eq {d : ℕ} (v : Vector) (a : I → ℕ) (h : ∀ z, ¬z < d → v z = 0) :
    (remember d v a).vec = v := by
  funext z
  by_cases hz : z < d
  · simp [remember, hz]
  · simp [remember, hz, h z hz]

def stitch (s : Finset I) (a b : I → ℕ) : I → ℕ := fun i => if i ∈ s then a i else b i

def glue (s : Finset I) (p q d : ℕ) (x y : Entry I) : Entry I :=
  remember d (combine p q d x.vec y.vec) (stitch s x.lab y.lab)

theorem glue_vec {s : Finset I} {p q d : ℕ} (hd : 0 < d) (x y : Entry I) :
    (glue s p q d x y).vec = combine p q d x.vec y.vec :=
  remember_eq _ _ (fun _ hz => project_out hd hz _)

/-- Leaf choices have only d names, even if the original modulus is much larger. -/
def seeds (_i : I) (k d : ℕ) : List (Entry I) :=
  (List.range d).map fun a => ⟨unitVec k d a, fun _ => a⟩

def splice (s : Finset I) (p q d : ℕ) (xs ys : List (Entry I)) : List (Entry I) :=
  xs.flatMap fun x => ys.map fun y => glue s p q d x y

def table (n : I → ℕ) : Plan I → ℕ → List (Entry I)
  | .empty, d => prune d [⟨fun z => if z = 0 then 1 else 0, fun _ => 0⟩]
  | .one i, d => prune d (seeds i (n i) d)
  | .fork l r, d =>
    let p := spanOf n l.rows
    let q := spanOf n r.rows
    let m := middle p q d
    prune d (splice l.rows p q d (table n l (p.gcd m)) (table n r (q.gcd m)))

def winner (n : I → ℕ) (t : Plan I) : Entry I :=
  (table n t 1).headD ⟨fun _ => 0, fun _ => 0⟩

def holes (n : I → ℕ) (t : Plan I) := (winner n t).vec 0

def witness (n : I → ℕ) (t : Plan I) : I → ℕ := (winner n t).lab

theorem scalar {n : I → ℕ} {t : Plan I} {x : Entry I} (hx : x ∈ table n t 1) :
    table n t 1 = [x] := by
  cases t <;> rw [table] at hx ⊢ <;> exact prune_scalar _ x hx

theorem is_winner {n : I → ℕ} {t : Plan I} {x : Entry I} (hx : x ∈ table n t 1) :
    winner n t = x := by rw [winner, scalar hx]; rfl

end Frontier
