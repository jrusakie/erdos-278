import Frontier.Layered.Output

/-! The grid ranges over the low choices and the least universal
moduli for independent high choices. It need not be small. -/
namespace Frontier.Layered
open Finset
variable {I : Type*} [DecidableEq I]
variable {n w a b c : I → ℕ} {d : ℕ} {rows : List I}

def grid (u : I → ℕ) : List I → List (I → ℕ)
  | [] => [fun _ => 0]
  | i::l => (grid u l).flatMap fun f => (List.range (u i)).map (Function.update f i)

theorem grid_size (w : I → ℕ) (l : List I) (hl : l.Nodup) :
    (grid w l).length = ∏ i ∈ l.toFinset, w i := by
  induction l with
  | nil => simp [grid]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [grid,List.length_flatMap,List.toFinset_cons,prod_insert (by simpa using hi)]
    simp [ih hl,mul_comm]

theorem grid_covers (u a : I → ℕ) (hu : ∀ i, 0 < u i) (l : List I) :
    ∃ b ∈ grid u l, ∀ i ∈ l.toFinset, a i ≡ b i [MOD u i] := by
  induction l with
  | nil => exact ⟨_,List.mem_singleton_self _,by simp⟩
  | cons i l ih =>
    obtain ⟨b,hb,hc⟩ := ih
    refine ⟨Function.update b i (a i % u i),
      List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.mod_lt _ (hu i)),rfl⟩⟩,?_⟩
    intro j hj
    by_cases h : j = i
    · subst j
      rw [Function.update_self]
      exact (Nat.mod_modEq _ _).symm
    · rw [Function.update_of_ne h]
      rw [List.toFinset_cons] at hj
      exact hc j ((mem_insert.mp hj).resolve_left h)

def raw (hn : ∀ i, 0 < n i) (rows : List I) (d : ℕ) :=
  let anchors := grid (Glue.lock n rows.toFinset d) rows.dedup
  (grid (fun i => (n i).gcd d) rows.dedup).flatMap
    fun b => anchors.map fun a => propose hn rows d b a

theorem raw_size (hn : ∀ i, 0 < n i) (rows : List I) (d : ℕ) :
    (raw hn rows d).length =
      (∏ i ∈ rows.toFinset, (n i).gcd d) * ∏ i ∈ rows.toFinset, Glue.lock n rows.toFinset d i := by
  rw [raw,List.length_flatMap]
  simp [grid_size _ rows.dedup (List.nodup_dedup _),mul_comm]

end Frontier.Layered
