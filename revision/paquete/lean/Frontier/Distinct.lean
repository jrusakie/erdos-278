import Frontier.Binary
import Frontier.Probe
import Frontier.Selector.Exact

/-! For odd initial period even the much smaller class of distinct
exterior moduli, all different from the original moduli, suffices. -/
namespace Frontier
open Finset
open scoped Classical
noncomputable section

namespace Binary
variable {I : Type} {q k : ℕ} {e n : I → ℕ} {s : Finset I}

theorem codes (s : Finset I) : ∃ e : I → ℕ,
    Set.InjOn e (↑s) ∧ ∀ i ∈ s, e i < s.card := by
  let f := Fintype.equivFin ↥s
  let e := fun i => if hi : i ∈ s then (f ⟨i,hi⟩).val else 0
  refine ⟨e,?_,?_⟩
  · intro i hi j hj he
    change i ∈ s at hi
    change j ∈ s at hj
    unfold e at he
    rw [dite_eq_left hi,dite_eq_left hj] at he
    exact congrArg Subtype.val (f.injective (Fin.ext he))
  · intro i hi
    rw [show e i = (f ⟨i,hi⟩).val from dite_eq_left hi]
    simpa using (f ⟨i,hi⟩).isLt

theorem spine_inj : Function.Injective spine := by
  intro i j h
  exact Nat.succ.inj (Nat.pow_right_injective (by decide : 2 ≤ 2) h)

theorem disjoint_power (h : q.Coprime 2) (hn : ∀ i ∈ s, n i ∣ q)
    (hu : ∀ i ∈ s, n i ≠ 1) (i : I) (hi : i ∈ s) (j : ℕ) :
    n i * spine (e i) ≠ spine j := by
  intro he
  have hd : n i ∣ spine j := he ▸ Nat.dvd_mul_right _ _
  have hc : (n i).Coprime (spine j) := (h.of_dvd_left (hn i hi)).pow_right _
  exact hu i hi ((Nat.coprime_self _).mp (hc.of_dvd_right hd))

theorem lifted_inj (h : q.Coprime 2) (hn : ∀ i ∈ s, n i ∣ q)
    (hu : ∀ i ∈ s, n i ≠ 1) (he : Set.InjOn e (↑s)) (k : ℕ) :
    Set.InjOn (lifted n e) (↑(s.disjSum (range k))) := by
  intro x hx y hy hxy
  rcases mem_disjSum.mp hx with ⟨i,hi,rfl⟩|⟨j,hj,rfl⟩ <;>
    rcases mem_disjSum.mp hy with ⟨l,hl,rfl⟩|⟨m,hm,rfl⟩
  · have eq : n i * spine (e i) = n l * spine (e l) := hxy
    have hc (z : I) (hz : z ∈ s) (t : ℕ) : (spine t).Coprime (n z) :=
      ((h.of_dvd_left (hn _ hz)).pow_right _).symm
    have hd₁ : spine (e i) ∣ spine (e l) := (hc l hl _).dvd_of_dvd_mul_left
      (eq ▸ dvd_mul_left _ _)
    have hd₂ : spine (e l) ∣ spine (e i) := (hc i hi _).dvd_of_dvd_mul_left
      (eq.symm ▸ dvd_mul_left _ _)
    exact congrArg Sum.inl (he hi hl (spine_inj (Nat.dvd_antisymm hd₁ hd₂)))
  · exact (disjoint_power (e := e) h hn hu i hi m hxy).elim
  · exact (disjoint_power (e := e) h hn hu l hl j hxy.symm).elim
  · exact congrArg Sum.inr (spine_inj hxy)

theorem lifted_dvd (hn : ∀ i ∈ s, n i ∣ q) (he : ∀ i ∈ s, e i < k) :
    ∀ i ∈ s.disjSum (range k), lifted n e i ∣ q*2^k := by
  intro i hii
  rcases mem_disjSum.mp hii with ⟨i,hi,rfl⟩|⟨j,hj,rfl⟩
  · exact Nat.mul_dvd_mul (hn _ hi) (spine_dvd (he i hi))
  · exact (spine_dvd (mem_range.mp hj)).trans (dvd_mul_left _ _)

theorem external {P : ℕ} (h : P.Coprime 2) (n e : I → ℕ) (i : I ⊕ ℕ) :
    ¬ lifted n e i ∣ P := by
  have hh (j : ℕ) : 2 ∣ spine j := dvd_pow_self _ (Nat.succ_ne_zero _)
  have he : 2 ∣ lifted n e i := by
    cases i with
    | inl i => exact (hh (e i)).trans (dvd_mul_left _ _)
    | inr j => exact hh _
  exact fun hi => (Nat.prime_two.coprime_iff_not_dvd.mp h.symm) (he.trans hi)

end Binary

open Binary

theorem DistinctTailLe.probe {P d : ℕ} {U : Set Vector} {v : Vector}
    (h : DistinctTailLe P d U v) (hp : P.Coprime 2) : ProbeLe P d U v := by
  intro I n s q hq hg ho hn b
  have hd : d ∣ q := hg ▸ Nat.gcd_dvd_right P q
  by_cases hu : ∀ i ∈ s, n i ≠ 1
  · obtain ⟨e,hi,he⟩ := codes s
    obtain ⟨b₀,h₀⟩ := realizes hq (ho hp) hd hn he b v
    have hg' : P.gcd (q * 2^s.card) = d := by
      rw [Nat.gcd_comm,(hp.pow_right s.card).symm.gcd_mul_right_cancel,Nat.gcd_comm,hg]
    obtain ⟨u,hU,b',hb'⟩ := h _ _ _ _ (Nat.mul_pos hq (Nat.two_pow_pos s.card)) hg'
      (lifted_dvd hn he) (lifted_inj (ho hp) hn hu hi _) (fun i _ => external hp n e i) b₀
    exact ⟨u,hU,_, (dominates hq (ho hp) hd hn b' u).trans (hb'.trans h₀)⟩
  · push Not at hu
    obtain ⟨i,hi,he⟩ := hu
    obtain ⟨u,hU,_⟩ := h Unit (fun _ => 1) ∅ q hq hg (by simp) (by simp) (by simp) (fun _ => 0)
    have hz (x : ℕ) : ¬ avoids n s b x := by
      intro hx
      exact hx i hi (by rw [he]; exact Nat.modEq_one)
    exact ⟨u,hU,b,by simp [observe,hz]⟩

/-- Exact characterization against distinct continuations when the
initial block has odd period. The forward (safe deletion) direction
from prices to continuations holds for every positive period. -/
theorem distinct_iff {P d : ℕ} {U : Set Vector} {v : Vector}
    (hP : 0 < P) (hd : d ∣ P) (hp : P.Coprime 2) :
    DistinctTailLe P d U v ↔ PriceLe d U v :=
  ⟨fun h => Grid.lists_realize hP hd (h.probe hp), fun h => h.tail.distinct⟩

end
end Frontier
