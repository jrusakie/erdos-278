import Frontier.Scale.Growth
import Frontier.Abundant.Densities

/-! All sufficiently large row counts. Every modulus is squarefree.
Both the value and the reduced witnesses are functions of the
moduli alone. Every counted density is attained on a minimal graph. -/
namespace Frontier.Scale
open Finset
open scoped Classical
noncomputable section
variable {k t m r : ℕ} {D : Finset ℕ}
open Anchor Abundant Orbit
variable {p : Rows D m → ℕ}
open Filter CongruenceCovering

theorem Design.recognized (h : Design r k D m p) : Recognized (moduli p) univ := by
  have hh : 1 < (longs D m).card := by
    rw [long_size]
    have := h.scale.start
    have := index_le k
    have := h.half
    have := h.scale.lower
    omega
  have hw : 1 < D.card := by
    rw [h.base.size]
    have := wide h.scale.start
    have := h.scale.start
    omega
  exact recognize h.privatePart h.groups hh hw h.large.short h.margin

structure Example {I : Type} [Fintype I] (r : ℕ) (n : I → ℕ) : Prop where
  size : Fintype.card I = r
  pos : ∀ i, 0 < n i
  distinct : Function.Injective n
  squarefree : ∀ i, Squarefree (n i)
  low : r^3 * Nat.log 2 r ≤ 16 * bits n^2
  high : bits n^2 ≤ 20 * (r^3 * Nat.log 2 r)
  values : 2^bits n ≤ (densities n).card ^ 80
  occur : ∀ δ ∈ densities n, ∃ a : I → ℕ, Abundant.Minimal n univ a ∧
    HasNatDensity {x : ℕ | Covered n (fun i => (a i : ℤ)) x} δ
  recognized : Recognized n univ
  holes : Abundant.answer n < 1
  maximum : IsGreatest {δ : ℝ | ∃ b : I → ℤ, HasNatDensity {x : ℕ | Covered n b x} δ}
    (Abundant.answer n)
  witness : HasNatDensity {x : ℕ | Covered n (fun i => (Abundant.residues n i : ℤ)) x}
    (Abundant.answer n)
  small : ∀ i, Abundant.residues n i < n i
  equality : ∀ b : I → ℤ, HasNatDensity {x : ℕ | Covered n b x} (Abundant.answer n) ↔
    optimalGraph n (reduce n b)

theorem Design.example (h : Design r k D m p) : Example r (moduli p) := by
  have hp := h.privatePart.pos
  have hv := h.many_values
  rw [← number_densities hp] at hv
  obtain ⟨hl,hu⟩ := h.length
  obtain ⟨hm,ha,hs,he⟩ := Abundant.correct h.recognized
  exact ⟨h.card,hp,h.inj,h.free,hl,hu,hv,fun _ => attained_minimal hp,h.recognized,
    no_cover h.recognized,hm,ha,hs,he⟩

theorem separation (hr : 16777216 ≤ r) :
    ∃ (I : Type) (inst : Fintype I) (n : I → ℕ), @Example I inst r n := by
  obtain ⟨k,D,m,p,h⟩ := construct hr
  exact ⟨Rows D m,inferInstance,moduli p,h.example⟩

end
end Frontier.Scale
