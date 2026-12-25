import Frontier.Abundant.Minimal

/-! All d^m words of the m long rows give pairwise incomparable,
edge-minimal meeting graphs. -/
namespace Frontier.Abundant
open Finset Orbit Anchor
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
variable {H : Finset I} {D : Finset ℕ} {M : ℕ}
def fill (a : I → ℕ) (H : Finset I) (f : ↥H → Fin d) (i : I) :=
  if hi : i ∈ H then (f ⟨i,hi⟩).val else a i

theorem fixed_at (a : I → ℕ) (f : ↥H → Fin d) (hi : i ∈ s \ H) :
    fill a H f i = a i := dite_eq_right (mem_sdiff.mp hi).2

theorem word (a : I → ℕ) (f : ↥H → Fin d) (i : ↥H) :
    fill a H f i.val = (f i).val := dite_eq_left i.property

theorem preserve (ha : Full n (s \ H) d D a) (f : ↥H → Fin d) :
    Full n (s \ H) d D (fill a H f) := by
  refine ⟨ha.size,?_⟩
  intro q hq i hi j hj he
  have hi' : i ∈ group n (s \ H) d q := hi
  have hj' : j ∈ group n (s \ H) d q := hj
  change fill a H f i % q = fill a H f j % q at he
  rw [fixed_at _ _ (mem_filter.mp hi').1,fixed_at _ _ (mem_filter.mp hj').1] at he
  exact ha.rigid _ hq hi hj he

theorem antichain (hp : Private n s d) (h : Shape n s d D H) (ha : Full n (s \ H) d D a)
    (f : ↥H → Fin d) : Minimal n s (fill a H f) ∧
      ∀ g, Compact.Nested n s (fill a H f) (fill a H g) → f = g := by
  refine ⟨minimal hp h (preserve ha f),?_⟩
  intro g hn
  funext i
  apply Fin.ext
  suffices hh : (f i).val ≡ (g i).val [MOD d] from
    hh.eq_of_lt_of_lt (f i).isLt (g i).isLt
  have he : ∀ q ∈ D, (f i).val ≡ (g i).val [MOD q] := by
    intro q hq
    obtain ⟨j,hj,hj',hh⟩ := ha.read hq (h.base.1 _ hq) (f i).val
    have hu : q ∣ Anchor.low n d i.val := by
      rw [h.full _ i.property,h.total]
      exact dvd_prod_of_mem _ hq
    have hm : fill a H f i.val ≡ fill a H f j [MOD q] := by
      rw [word,fixed_at _ _ hj]
      exact hh
    have ht := directed hp hn (h.subset i.property) (sdiff_subset hj) hu hj' hm
    rw [word,fixed_at _ _ hj] at ht
    exact hh.trans ht.symm
  exact ((agree_lcm (n := fun i : ↥D => i.val) (s := univ)).mp
    (fun q _ => he _ q.property)).of_dvd (dvd_of_eq (product_lcm h))

end
end Frontier.Abundant
