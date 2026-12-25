import Frontier.Glue.Extend

/-! No assumption that the moduli are coprime. A finite set of endpoints
and a bound on the positive moduli suffice. -/
namespace Frontier.Glue
open Finset
open scoped Classical
noncomputable section

variable {V : Type*}
variable {E : Edges V} {M : ℕ}

theorem assign (h : Bounds E M) (hc : Balanced E) (s : Finset V) :
    ∃ f, PartialFit E s f := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,fun _ hu => (notMem_empty _ hu).elim⟩
  | @insert x s hx ih =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨b,hb⟩ := extend_one h hf x
    let g (i : V) := if i = x then b else f i
    have gx : g x = b := by simp [g]
    have go (y : V) (hy : y ∈ s) : g y = f y :=
      ite_eq_right (fun he : y = x => hx (he ▸ hy))
    refine ⟨g,?_⟩
    intro u hu v hv m a w
    rcases mem_insert.mp hu with rfl|hu'
    · rcases mem_insert.mp hv with rfl|hv
      · simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr (hc _ _ _ w)).add_left (g _)
      · rw [gx,go _ hv]
        exact forwards (walk_bounds h w).1 (hb _ hv _ _ w.back)
    · rcases mem_insert.mp hv with rfl|hv'
      · rw [go _ hu',gx]
        exact hb _ hu' _ _ w
      · rw [go _ hu',go _ hv']
        exact hf _ hu' _ hv' _ _ w

theorem solvable (h : Bounds E M) (s : Finset V) (hs : ∀ x y m a, E x y m a → x ∈ s ∧ y ∈ s) :
    (∃ f, Fits E f) ↔ Balanced E := by
  constructor
  · rintro ⟨f,hf⟩
    exact necessary h hf
  · intro hc
    obtain ⟨f,hf⟩ := assign h hc s
    exact ⟨f,fun x y m a w => hf x (hs _ _ _ _ w).1 y (hs _ _ _ _ w).2 m a (.edge w)⟩

end
end Frontier.Glue
