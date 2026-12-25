import Frontier.Paths.Orders
import Frontier.Paths.Rows
import Mathlib.Data.Fin.VecNotation

/-! Three colours can make all requested edges avoidable even
though the sets of attainable masks differ. With two colours,
the effect of pinning two equal colours depends on the path. -/
namespace Frontier.Paths.Example
open Finset Peel Conflict
open scoped Classical
noncomputable section

def fork : Edges (Fin 3) := {(0,2),(1,2)}
def pins : Finset (Fin 3) := {0,1}
def a : Fin 3 → ℕ := ![0,0,2]
def b : Fin 3 → ℕ := ![0,1,2]
def three : Fin 3 → ℕ := ![3,6,15]
def two : Fin 3 → ℕ := ![2,6,10]

theorem clear {n x y : Fin 3 → ℕ} (hn : ∀ i, 0 < n i)
    (hy : ∀ e ∈ fork, e ∉ graph n y) : Higher n fork pins x y := by
  apply (higher hn).mpr
  intro z _
  refine ⟨y,fun _ _ => rfl,?_⟩
  intro e he
  obtain ⟨h,hg⟩ := mem_outcome.mp he
  exact (hy e h hg).elim

theorem monotone (n : Fin 3 → ℕ) (E : Edges (Fin 3)) (x : Fin 3 → ℕ) :
    Below n E pins x a := by
  intro i j
  apply Finset.lcm_dvd
  intro d hd
  have hh := (mem_filter.mp hd).1
  obtain ⟨hi,hj,_⟩ := mem_tests.mp hh
  have h : ∀ k ∈ pins, a k = 0 := by decide
  apply (read hh a).mp
  rw [h _ hi,h _ hj]

theorem strict :
    Higher three fork pins a b ∧ Higher three fork pins b a ∧
    key three fork pins a ≠ key three fork pins b := by
  have hn : ∀ i, 0 < three i := by decide
  refine ⟨clear hn ?_,clear hn ?_,?_⟩
  · simp [fork,mem_graph,three,b,Nat.ModEq]
  · simp [fork,mem_graph,three,a,Nat.ModEq]
  intro h
  have hp : Segment three fork 0 1 {2} 3 :=
    .cons (k:=2) (T:=∅) (d:=3) (by simp [Arc,fork])
      (.one (by simp [Arc,fork]) (by decide)) (by decide) (by decide) (by decide)
  have he := (equal_key.mp h 0 (by decide) 1 (by decide) _ (by simp [pins]) _ hp).mp (by decide)
  exact (by decide : ¬ b 0 ≡ b 1 [MOD 3]) he

theorem direction :
    Below two fork pins b a ∧ ¬ Higher two fork pins a b ∧
    Below two {(0,1)} pins b a ∧ ¬ Higher two {(0,1)} pins b a := by
  have hn : ∀ i, 0 < two i := by decide
  refine ⟨monotone _ _ _,?_,monotone _ _ _,?_⟩
  · intro h
    let x : Fin 3 → ℕ := ![0,0,1]
    have hx : Fixed pins a x := by unfold Fixed; decide
    obtain ⟨y,hy,he⟩ := (higher hn).mp h x hx
    have hu : ∀ e ∈ fork, e ∉ graph two x := by
      simp [fork,mem_graph,two,x,Nat.ModEq]
    have ne (i : Fin 3) (hi : i ∈ pins) (hf : (i,2) ∈ fork)
        (hd : (two i).gcd (two 2) = 2) : b i % 2 ≠ y 2 % 2 := by
      intro hk
      apply hu (i,2) hf
      have hh : (i,2) ∈ graph two y := by
        rw [mem_graph,hy i hi,hd]
        exact hk
      exact (mem_outcome.mp (he (mem_outcome.mpr ⟨hf,hh⟩))).2
    have ht : 0 % 2 ≠ y 2 % 2 := ne 0 (by decide) (by decide) (by decide)
    have hv : 1 % 2 ≠ y 2 % 2 := ne 1 (by decide) (by decide) (by decide)
    omega
  intro h
  obtain ⟨y,hy,he⟩ := (higher hn).mp h b (fun _ _ => rfl)
  have hm : (0,1) ∈ graph two y := by
    rw [mem_graph,hy 0 (by decide),hy 1 (by decide)]
    decide
  have hv := (mem_outcome.mp (he (mem_outcome.mpr ⟨mem_singleton_self _,hm⟩))).2
  rw [mem_graph] at hv
  exact (by decide : ¬ b 0 ≡ b 1 [MOD (two 0).gcd (two 1)]) hv

end
end Frontier.Paths.Example
