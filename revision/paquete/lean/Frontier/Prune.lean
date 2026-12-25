import Frontier.Arithmetic

/-! An executable Pareto frontier. Every surviving record keeps its own labels. -/
namespace Frontier

structure Entry (I : Type*) where
  vec : Vector
  lab : I → ℕ

variable {I : Type*}

def beats (d : ℕ) (u v : Entry I) : Bool :=
  (List.range d).all fun z => decide (u.vec z ≤ v.vec z)

@[simp] theorem beats_iff {d : ℕ} {u v : Entry I} :
    beats d u v = true ↔ Below d u.vec v.vec := by
  simp [beats, Below, List.all_eq_true]

@[simp] theorem beats_false {d : ℕ} {u v : Entry I} :
    beats d u v = false ↔ ¬Below d u.vec v.vec := by
  rw [← beats_iff]
  cases beats d u v <;> decide

def prune (d : ℕ) : List (Entry I) → List (Entry I)
  | [] => []
  | v :: vs =>
    let ts := prune d vs
    if ts.any (fun w => beats d w v) then ts else
      v :: ts.filter (fun w => !(beats d v w))

theorem prune_subset (d : ℕ) (vs : List (Entry I)) : prune d vs ⊆ vs := by
  induction vs with
  | nil => exact List.Subset.refl _
  | cons v vs ih =>
    rw [prune]
    intro x hx
    split at hx
    · exact List.mem_cons_of_mem _ (ih hx)
    · rcases List.mem_cons.mp hx with h|h
      · exact List.mem_cons.mpr (.inl h)
      · exact List.mem_cons_of_mem _ (ih (List.mem_filter.mp h).1)

theorem prune_covers (d : ℕ) (vs : List (Entry I)) {x : Entry I} (hx : x ∈ vs) :
    ∃ y ∈ prune d vs, Below d y.vec x.vec := by
  induction vs with
  | nil => simp at hx
  | cons v vs ih =>
    rw [prune]
    split
    next ht =>
      rcases List.mem_cons.mp hx with he|h
      · subst x
        simpa only [List.any_eq_true, beats_iff] using ht
      · exact ih h
    next =>
      rcases List.mem_cons.mp hx with he|h
      · subst x
        exact ⟨v, List.mem_cons_self, Below.refl _ _⟩
      obtain ⟨w, hw, hle⟩ := ih h
      by_cases hv : Below d v.vec w.vec
      · exact ⟨v, List.mem_cons_self, hv.trans hle⟩
      · exact ⟨w, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hw, by simp [hv]⟩), hle⟩

def apart (d : ℕ) (x y : Entry I) : Prop :=
  ¬ Below d x.vec y.vec ∧ ¬ Below d y.vec x.vec

theorem prune_apart (d : ℕ) (vs : List (Entry I)) :
    (prune d vs).Pairwise (apart d) := by
  induction vs with
  | nil => simp [prune]
  | cons v vs ih =>
    rw [prune]
    split
    · exact ih
    next ht =>
      simp only [List.any_eq_true, beats_iff, not_exists, not_and] at ht
      rw [List.pairwise_cons]
      refine ⟨?_, ih.filter _⟩
      intro w hw
      obtain ⟨hm,hb⟩ := List.mem_filter.mp hw
      exact ⟨by simpa using hb, ht _ hm⟩

theorem prune_scalar (vs : List (Entry I)) (x : Entry I) (hx : x ∈ prune 1 vs) :
    prune 1 vs = [x] := by
  have ha := prune_apart 1 vs
  cases h : prune 1 vs with
  | nil => simp [h] at hx
  | cons y ys =>
    rw [h] at hx ha
    cases ys with
    | nil => simp at hx; rw [hx]
    | cons z zs =>
      have hz := (List.pairwise_cons.mp ha).1 z List.mem_cons_self
      have hb (a b : Vector) (hle : a 0 ≤ b 0) : Below 1 a b := by
        intro k hk
        obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
        exact hle
      rcases le_total (y.vec 0) (z.vec 0) with hle|hle
      · exact (hz.1 (hb _ _ hle)).elim
      · exact (hz.2 (hb _ _ hle)).elim

end Frontier
