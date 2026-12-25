import Frontier.Balance.Identify

/-! When no logarithm vanishes, groupings tying the reference must
be permutations. Exact matches can only produce exact near successors. -/
namespace Frontier.Balance
open Finset
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] {K μ S T : ℝ} {r t z y : J → ℝ} {f : J → J}

def Permuted (r z : J → ℝ) := ∃ e : J ≃ J, ∀ i, z (e i) = r i

theorem packed (e : J ≃ J) (r : J → ℝ) (i : J) : pack e r (e i) = r i := by
  simp [pack,sum_filter]

theorem permute (hz : ∀ i, z i ≠ 0) (h : z = pack f r) : Permuted r z := by
  have hs : Function.Surjective f := by
    intro i
    by_contra! hh
    apply hz i
    rw [h,pack,sum_filter]
    exact sum_eq_zero fun j _ => ite_eq_right (hh j)
  let e := Equiv.ofBijective f ((Finite.surjective_iff_bijective).mp hs)
  exact ⟨e,fun i => by rw [h]; exact packed e r i⟩

theorem Permuted.step (h : Permuted r z) (hp : Ratio K μ) (hr : Frame K S r)
    (ht : Frame K T t) (hs : T ≤ μ*S) (hy : Near K T y) (hf : Moves r t z y f) :
    Permuted t y := by
  obtain ⟨e,he⟩ := h
  have hz : z = pack e r := funext (fun j => by
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [he,packed])
  have hm : Moves r t z (pack e t) e := fun i => by rw [hz,sub_self,zero_add]
  have hn : Near K T (pack e t) := fun i => by
    have hh := ht.small e i
    linarith [abs_nonneg (pack e t i)]
  have heq := unique hp hr ht hs hf hy hm hn
  exact ⟨e,fun i => by rw [heq,packed]⟩

variable {s : Finset ℕ} {k B : ℕ} {u v : J → ℕ} {a b : ℕ → J}

omit [Fintype J] in
theorem recover_all (h : Allowed k B s) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hm : ∀ i, u i ∣ B) (hn : ∀ i, v i ∣ B)
    (he : Permuted (raw s v a) (raw s u b)) :
    ∃ e : J ≃ J, (∀ i, u (e i) = v i) ∧ (∀ p ∈ s, b p = e (a p)) := by
  obtain ⟨e,he⟩ := he
  have hh (i : J) := recover h hu hv hm hn (he i)
  refine ⟨e,fun i => (hh i).1,?_⟩
  intro p hp
  have h₀ : p ∈ bin s b (e (a p)) := by
    rw [(hh (a p)).2]
    exact mem_filter.mpr ⟨hp,rfl⟩
  exact (mem_filter.mp h₀).2

end
end Frontier.Balance
