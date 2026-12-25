import Frontier.Difference.Test

/-! Materialize every reduced matrix as data. The elimination retains
one pivot row per step for recovery. No fallback to a recursive query. -/
namespace Frontier.Difference
open Glue
variable {V : Type*}
variable [DecidableEq V] {X : Type*}

abbrev Line (V : Type*) := List (V × Rule)
abbrev Packed (V : Type*) := List (V × Line V)

def cache (l : List V) (W : System V) : Packed V :=
  l.map fun i => (i,l.map fun j => (j,W i j))

def fetch (k : V) : List (V × X) → Option X
  | [] => none
  | (u,x)::l => if u = k then some x else fetch k l

theorem read_map {k : V} {l : List V} (h : k ∈ l) (f : V → X) :
    fetch k (l.map fun i => (i,f i)) = some (f k) := by
  induction l with
  | nil => simp at h
  | cons i l ih =>
    rw [List.map_cons,fetch]
    split
    · next he => rw [he]
    · next he => exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm he))

def line (P : Packed V) (i : V) : Line V := (fetch i P).getD []

def render (P : Packed V) (i j : V) : Rule := (fetch j (line P i)).getD whole

theorem read_matrix {l : List V} (W : System V) {i j : V} (hi : i ∈ l) (hj : j ∈ l) :
    render (cache l W) i j = W i j := by
  rw [render,line,cache,read_map hi (fun a => l.map fun b => (b,W a b)),Option.getD_some,
    read_map hj (W i),Option.getD_some]

omit [DecidableEq V] in
theorem merge_eq {l : List V} {u v : V → Rule} (h : ∀ i ∈ l, u i = v i) :
    merge l u = merge l v := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [merge,merge,h i List.mem_cons_self,ih (fun _ hi => h _ (List.mem_cons_of_mem _ hi))]

def unwind (k : V) (l : List V) (row : Line V) (f : V → ℕ) :=
  (merge l (fun i => request ((fetch i row).getD whole) (f i))).map
    fun p => Function.update f k p.offset

def fast : List V → Packed V → Option (V → ℕ)
  | [],_ => some (fun _ => 0)
  | k::l,P =>
    if checkLoop (render P k k) then
      let row := line P k
      let next := cache l (reduce (render P) k)
      (fast l next).bind (unwind k l row)
    else none

def evaluate (l : List V) (W : System V) := fast l (cache l W)

theorem agree (l : List V) (W : System V) (P : Packed V)
    (h : ∀ i ∈ l, ∀ j ∈ l, render P i j = W i j) :
    fast l P = solve l W := by
  induction l generalizing W P with
  | nil => rfl
  | cons k l ih =>
    have hk : ∀ j ∈ k::l, render P k j = W k j := h _ List.mem_cons_self
    have hc : ∀ i ∈ l, ∀ j ∈ l,
        render (cache l (reduce (render P) k)) i j = reduce W k i j := by
      intro i hi j hj
      have hi' := List.mem_cons_of_mem k hi
      have hj' := List.mem_cons_of_mem k hj
      rw [read_matrix _ hi hj,reduce,reduce,h i hi' j hj',hk i hi',hk j hj']
    have hu (f : V → ℕ) :
        unwind k l (line P k) f =
          (merge l (replies W k f)).map (fun p => Function.update f k p.offset) := by
      have he : merge l (fun i => request ((fetch i (line P k)).getD whole) (f i)) =
          merge l (replies W k f) := by
        apply merge_eq
        intro i hi
        exact congrArg (fun r => request r (f i)) (hk i (List.mem_cons_of_mem k hi))
      rw [unwind,he]
    rw [fast,solve,hk k List.mem_cons_self]
    simp only [ih _ _ hc,funext hu]

theorem same (l : List V) (W : System V) : evaluate l W = solve l W :=
  agree l W _ (fun _ hi _ hj => read_matrix W hi hj)

def tabulated {r : V → ℕ} (hr : ∀ i, 0 < r i) (d : ℕ) (rows : List V)
    (U : ℕ → Finset V) (C : ℕ → V → ℕ) :=
  evaluate (vertices d rows) (matrix hr U C)

theorem tabulated_eq {r : V → ℕ} (hr : ∀ i, 0 < r i) (d : ℕ) (rows : List V)
    (U : ℕ → Finset V) (C : ℕ → V → ℕ) :
    tabulated hr d rows U C = test hr d rows U C := same _ _

end Frontier.Difference
