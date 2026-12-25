import Frontier.Frozen.Contract

/-! No irredundant menu, even allowing every arithmetic permutation,
serves all fixed exterior choices for this six-row input. -/
namespace Frontier.Frozen.Four
open Finset
open scoped Classical
noncomputable section
open Orbit

def flag (i : ℕ) := if i < 2 then 1 else 0
theorem cost (v : Vector) : bill 4 flag v = v 0 + v 1 := by
  simp [bill,flag,sum_range_succ]

theorem loses {v : Vector} (h : good v) : bill 4 flag target < bill 4 flag v := by
  have he := h 0 (by decide) 1 (by decide)
  have hn : ¬ (0 ≡ 1 [MOD 2]) := by decide
  rw [cost,cost,display.1,display.2.1]
  by_contra! hh
  exact hn (he (by omega) (by omega))

theorem invariant {v u : Vector} (he : Equivalent 4 v u) (h : good u) : good v := by
  obtain ⟨f,hf,hw⟩ := (motion_iff (by decide : 0 < 4)).mp he
  intro x hx y hy ha hb
  exact (hf.keep x hx y hy 2 (by decide)).mpr
    (h _ (hf.lt hx) _ (hf.lt hy) ((hw x hx).trans ha) ((hw y hy).trans hb))

theorem without : ¬ Tests 4 menu target := by
  intro h
  obtain ⟨_,⟨a,ha,rfl⟩,f,hf,he⟩ := h flag
  exact (loses (invariant (hf.equivalent (fun _ _ => rfl)) ha)).not_ge he

theorem canonical_good {S : Finset Vector}
    (h : Menu.Basis 4 (Menu.universeOf Family.size rows 4) S) {v : Vector} (hv : v ∈ S) :
    good v := by
  have hi : menu ⊆ Menu.universeOf Family.size rows 4 := by
    rintro _ ⟨a,_,rfl⟩
    exact ⟨a,rfl⟩
  have hh := (Menu.supports_iff _ _ _ _).mp valid
  obtain ⟨_,⟨a,ha,rfl⟩,he⟩ :=
    ((Menu.property Family.positive divisor h).1 menu hi).mp hh v hv
  exact invariant he ha

theorem actual (k : ℕ) :
    ∃ t : Finset ℕ, t.Nonempty ∧ (∀ i ∈ t, ∃ p, p.Prime ∧ k < p ∧ i = 4*p) ∧
      Disjoint rows t ∧ (spanOf Family.size rows).gcd (spanOf id t) = 4 ∧
      ∃ b, ∀ a, good (V a) →
        (clear Family.size (rows ∪ t) (stitch rows (marks 0 1) b)).card <
        (clear Family.size (rows ∪ t) (stitch rows a b)).card := by
  let P := spanOf Family.size rows
  obtain ⟨t,ht,hl,hg,b,hb⟩ := probes (span_pos Family.positive rows) divisor (P+k) flag target
  have hi (i) (hi : i ∈ t) : P < i := by
    obtain ⟨p,_,hp,rfl⟩ := hl i hi
    omega
  have hst := Menu.far_away (show spanOf Family.size rows ≤ P from le_rfl) hi
  refine ⟨t,ht,?_,hst,hg,b,?_⟩
  · intro i hi
    obtain ⟨p,hp,hk,he⟩ := hl i hi
    exact ⟨p,hp,by omega,he⟩
  intro a ha
  rw [Menu.count hi hst hg,Menu.count hi hst hg]
  exact lt_of_not_ge (fun he => (loses ha).not_ge (hb _ he))

end
end Frontier.Frozen.Four
