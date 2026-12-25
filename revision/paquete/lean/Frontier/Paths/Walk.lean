import Frontier.Paths.Limits

/-! Detours matter. A walk 0-2-0-1 transmits a modulus 2,
but the simple path 0-1 tests only modulus 6. Preserving all
rowwise projections is sufficient and can be strictly finer. -/
namespace Frontier.Paths.Example
open Finset Peel Conflict
open scoped Classical
noncomputable section

def tailEdges : Edges (Fin 3) := {(0,1),(0,2)}
def rowSizes : Fin 3 → ℕ := ![6,12,10]
def c : Fin 3 → ℕ := ![0,2,0]

theorem switched {u v x : Fin 3 → ℕ} (hu : ¬ u 0 ≡ u 1 [MOD 6])
    (hv : ¬ v 0 ≡ v 1 [MOD 6]) (hh : u 0 = v 0) (hx : Fixed pins u x) :
    ∃ y, Fixed pins v y ∧
      outcome rowSizes tailEdges y = outcome rowSizes tailEdges x := by
  let y := Function.update x 1 (v 1)
  have hy : Fixed pins v y := by
    intro i hi
    simp only [pins,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact (Function.update_of_ne (by decide : (0:Fin 3) ≠ 1) _ _).trans
        ((hx 0 (by decide)).trans hh)
    exact Function.update_self _ _ _
  refine ⟨y,hy,?_⟩
  ext e
  rw [mem_outcome,mem_outcome]
  apply and_congr_right
  intro he
  simp only [tailEdges,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl
  · rw [mem_graph,mem_graph,hx 0 (by decide),hx 1 (by decide),hy 0 (by decide),hy 1 (by decide)]
    exact iff_of_false hv hu
  rw [mem_graph,mem_graph,hy 0 (by decide),hx 0 (by decide),hh,
    show y 2 = x 2 from Function.update_of_ne (by decide : (2:Fin 3) ≠ 1) _ _]

theorem detour :
    byKey rowSizes tailEdges pins c b ∧ ¬ byRow rowSizes tailEdges pins c b ∧
    ¬ (c 0 ≡ c 1 [MOD 2] ↔ b 0 ≡ b 1 [MOD 2]) := by
  have hc : ¬ c 0 ≡ c 1 [MOD 6] := by decide
  have hb : ¬ b 0 ≡ b 1 [MOD 6] := by decide
  have hn : ∀ i, 0 < rowSizes i := by decide
  refine ⟨(exact hn).1.mpr ?_,?_,by decide⟩
  · ext H
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact switched hc hb rfl hx
    rintro ⟨x,hx,rfl⟩
    exact switched hb hc rfl hx
  intro h
  have h₀ : 6 ∣ periodAt rowSizes tailEdges 0 :=
    covered rowSizes tailEdges 0 1 (by simp [Arc,tailEdges])
  have h₁ : 6 ∣ periodAt rowSizes tailEdges 1 :=
    covered rowSizes tailEdges 1 0 (by simp [Arc,tailEdges])
  have he := h 0 (by decide) 1 (by decide) 2 ((by decide : 2 ∣ 6).trans h₀)
    ((by decide : 2 ∣ 6).trans h₁)
  exact (by decide : ¬ b 0 ≡ b 1 [MOD 2]) (he.mp (by decide))

end
end Frontier.Paths.Example
