import Frontier.Tariff.Exact

/-! No strong duality assumption. The common dual bound has an integral
certificate with *equal* loads and prescribed total test weight.
An optimal primal choice has integer cells and rational mixing. -/
namespace Frontier.Tariff
open Finset Separation Menu
open scoped Classical
noncomputable section
open _root_.Frontier.Alternative
variable {d k p q : ℕ} {u v z : Vector} {L R : Finset Vector}
variable {I : Type*} {n : I → ℕ} {s t : Finset I} {x : ℕ}
variable {H : ℕ}

def Primal (d : ℕ) (L R : Finset Vector) : Set ℝ :=
  {z | ∃ v ∈ R, ∃ y a, feasible d L y a ∧ bill d v y = z}

def Dual (d : ℕ) (L R : Finset Vector) : Set ℝ :=
  {z | ∀ v ∈ R, ∃ w : Pattern d → ℝ, (∀ t, 0 ≤ w t) ∧
    (∀ x < d, load w x ≤ v x) ∧ Guarantee L w z}

def Selected (k d : ℕ) (L : Finset Vector) (v : Vector) (c : ℝ) :=
  ∀ (w : Pattern d → ℝ) z, Calibrated k v w → Guarantee L w z → z ≤ c

theorem upper {y : ℕ → ℝ} {a : Bid d L → ℝ} {c : ℝ}
    (hy : feasible d L y a) (hv : bill d v y ≤ c) : Selected k d L v c :=
  fun _ _ hw hg => (weak hw hg hy).trans hv

theorem optimum (h : Exact p q d L R H) :
    IsLeast (Primal d L R) (H : ℝ) ∧ IsGreatest (Dual d L R) (H : ℝ) ∧
    ∃ v ∈ R, Selected (q/d) d L v H := by
  obtain ⟨v,hv,u,_,r,hm,he⟩ := h.2
  have ha := rational hm
  have ht := (cost_nat d u v).trans (congrArg (Nat.cast : ℕ → ℝ) he)
  refine ⟨⟨⟨_,hv,_,_,ha,ht⟩,?_⟩,⟨?_,?_⟩,_,hv,upper ha ht.le⟩
  · rintro _ ⟨v',hv',_,_,hh,rfl⟩
    obtain ⟨_,hw,hg⟩ := h.1 _ hv'
    exact weak hw hg hh
  · intro v' hv'
    obtain ⟨_,hw,hg⟩ := h.1 v' hv'
    exact ⟨_,hw.1,fun x h => (hw.2.2 x h).le,hg⟩
  intro c hc
  obtain ⟨_,hw,hx,hg⟩ := hc v hv
  exact (load_bound hw hx hg ha).trans_eq ht

end
end Frontier.Tariff
