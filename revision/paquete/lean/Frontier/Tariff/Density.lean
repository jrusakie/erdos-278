import Frontier.Tariff.Restore
import Frontier.Maximum

/-! A numerical LP certificate characterizes the computed answer
at every cut, including an empty side. -/
namespace Erdos278
open Finset CongruenceCovering Frontier Frontier.Menu Frontier.Tariff
open scoped Classical
noncomputable section
variable {A : Finset ℕ} {s t : Finset ↥A} {d H : ℕ} {L R : Finset Frontier.Vector}

abbrev modules (A : Finset ℕ) := fun i : ↥A => i.val

theorem lp_certificate (hA : ∀ i ∈ A, 0 < i)
    (hst : Disjoint s t) (hall : s ∪ t = univ)
    (hg : (spanOf (modules A) s).gcd (spanOf (modules A) t) = d)
    (hl : Basis d (universeOf (modules A) s d) L)
    (hr : Basis d (universeOf (modules A) t d) R) :
    Exact (spanOf (modules A) s) (spanOf (modules A) t) d L R H ↔
      H = holes (modules A) (canonical A) := by
  have hn : ∀ i, 0 < modules A i := fun i => hA i.val i.property
  have he := Cut.from_plan hn (canonical_valid A)
  rw [canonical_rows,← hall] at he
  have hh := (iff_exact hn hst hg hl hr).mp he
  exact ⟨fun h => Tariff.unique h hh,fun h => h.symm ▸ hh⟩

theorem lp_maximum (hA : ∀ i ∈ A, 0 < i)
    (hst : Disjoint s t) (hall : s ∪ t = univ)
    (hg : (spanOf (modules A) s).gcd (spanOf (modules A) t) = d)
    (hl : Basis d (universeOf (modules A) s d) L)
    (hr : Basis d (universeOf (modules A) t d) R) :
    ∃ H, Exact (spanOf (modules A) s) (spanOf (modules A) t) d L R H ∧
      IsLeast (Primal d L R) (H : ℝ) ∧ IsGreatest (Dual d L R) (H : ℝ) ∧
      erdos_278.parts.i.answer A =
        ((period (modules A) - H : ℕ) : ℝ) / period (modules A) ∧
      IsGreatest {δ : ℝ | ∃ a : ↥A → ℤ, HasNatDensity {x : ℕ | Covered (modules A) a x} δ}
        (((period (modules A) - H : ℕ) : ℝ) / period (modules A)) := by
  have h := (lp_certificate hA hst hall hg hl hr).mpr rfl
  have ho := optimum h
  exact ⟨_,h,ho.1,ho.2.1,rfl,erdos_278.parts.i A hA⟩

theorem lp_residues (hA : ∀ i ∈ A, 0 < i)
    (hst : Disjoint s t) (hall : s ∪ t = univ)
    (hg : (spanOf (modules A) s).gcd (spanOf (modules A) t) = d)
    (hl : Basis d (universeOf (modules A) s d) L)
    (hr : Basis d (universeOf (modules A) t d) R)
    (he : Exact (spanOf (modules A) s) (spanOf (modules A) t) d L R H)
    (b : ↥A → ℕ)
    (hv : Selected (spanOf (modules A) t/d) d L (profile (modules A) t d b) H) :
    ∃ c : ↥A → ℕ, ∃ i : Bid d L, ∀ a : ↥A → ℕ, profile (modules A) s d a = i.1.val →
      let z := stitch s a (repaint (modules A) (spanOf (modules A) t) d b c i.2.val)
      HasNatDensity {x : ℕ | Covered (modules A) (fun j => (z j : ℤ)) x}
        (erdos_278.parts.i.answer A) := by
  have hn : ∀ i, 0 < modules A i := fun i => hA i.val i.property
  obtain ⟨c,i,hc⟩ := recover hn hst hg hl hr he b hv
  refine ⟨c,i,fun a ha => ?_⟩
  let z := stitch s a (repaint (modules A) (spanOf (modules A) t) d b c i.2.val)
  have ht := lift_complement (modules A) z
  have hh := hc a ha
  rw [hall] at hh
  rw [hh,(lp_certificate hA hst hall hg hl hr).mp he] at ht
  change HasNatDensity _ (value (modules A) (canonical A))
  rw [value,← Nat.eq_sub_of_add_eq ht]
  exact limits hn _

end
end Erdos278
