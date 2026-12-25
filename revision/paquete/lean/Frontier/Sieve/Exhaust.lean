import Frontier.Sieve.Trace

/-! The terminal graph and its reconstruction map are computed
by a bounded recursion from the prescribed moves. -/
namespace Frontier.Sieve
open Finset Peel
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {n a b : I → ℕ} {G H : Edges I}
variable {i j u v : I} {d p k r s w h : ℕ} {x : I × ℕ}
open Conflict
variable {M : Finset (I × ℕ)}

def firstMove (S : Finset (I × ℕ)) (h : S.Nonempty) :=
  S.toList.head (by simpa using h.ne_empty)

omit [Fintype I] in
theorem first_mem (S : Finset (I × ℕ)) (h : S.Nonempty) : firstMove S h ∈ S :=
  mem_toList.mp (List.head_mem _)

def run (n : I → ℕ) (M : Finset (I × ℕ)) :
    ℕ → Edges I → Edges I × ((I → ℕ) → I → ℕ)
  | 0,G => (G,id)
  | k+1,G =>
    if h : (select n M G).Nonempty then
      let v := firstMove _ h
      let z := run n M k (step n G v)
      (z.1, turn n G v.1 v.2 ∘ z.2)
    else (G,id)

def Ended (n : I → ℕ) (M : Finset (I × ℕ)) (G : Edges I)
    (z : Edges I × ((I → ℕ) → I → ℕ)) :=
  z.1 ⊆ G ∧ Simple z.1 ∧ Stable n M z.1 ∧
  (∀ H ⊆ G, Stable n M H → H ⊆ z.1) ∧
  ∀ a, outcome n G (z.2 a) = outcome n z.1 a

theorem done (hG : Simple G) (hh : Stable n M G) : Ended n M G (G,id) :=
  ⟨Subset.rfl,hG,hh,fun _ h _ => h,fun _ => rfl⟩

theorem finished (hn : ∀ i, 0 < n i) (M : Finset (I × ℕ)) (hG : Simple G)
    (hk : G.card ≤ k) : Ended n M G (run n M k G) := by
  induction k generalizing G with
  | zero =>
    rw [run]
    apply done hG
    intro x _
    exact eq_of_subset_of_card_le (shrink n G x) (hk.trans (Nat.zero_le _))
  | succ k ih =>
    rw [run]
    split
    next ht =>
      let v := firstMove (select n M G) ht
      have hv : v ∈ select n M G := first_mem _ ht
      obtain ⟨hs,he,hc⟩ := proper hv
      have hG' : Simple (step n G v) := by rw [he]; exact simple_erase hG
      obtain ⟨hl,hu,ha,hk',hb⟩ := ih hG' (by omega)
      refine ⟨hl.trans (shrink _ _ _),hu,ha,fun H hH hh => hk' H (preserved hH hh hv) hh,?_⟩
      intro a
      change outcome n G (turn n G v.1 v.2 ((run n M k (step n G v)).2 a)) = _
      exact (repair hn hG hs _).trans ((congrArg (fun T => outcome n T
        ((run n M k (step n G v)).2 a)) he.symm).trans (hb a))
    next ht => exact done hG (stuck ht)

end
end Frontier.Sieve
