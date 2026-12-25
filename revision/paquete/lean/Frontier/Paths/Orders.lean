import Frontier.Paths.Pay

/-! A sharper distinction for objectives with nonnegative weights. -/
namespace Frontier.Paths
open Finset Peel Conflict
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c x y : I → ℕ} {S T U V W : Finset I}
variable {E F H K : Edges I} {i j k u v : I} {d e f : ℕ}
variable [Fintype I]

theorem lower (hn : ∀ i, 0 < n i) :
    Lower n E S a b ↔ Below n E S a b := by
  rw [order hn]
  constructor
  · intro h x hx
    obtain ⟨y,hy,hu⟩ := h (outcome n E x) inter_subset_left x hx
    refine ⟨y,hy,?_⟩
    intro e he
    obtain ⟨hE,hg⟩ := mem_outcome.mp he
    exact mem_outcome.mpr ⟨hE,by_contra fun ht =>
      hu.not_gt (penalize hn he hg ht inter_subset_right)⟩
  intro h F hf x hx
  obtain ⟨y,hy,he⟩ := h x hx
  exact ⟨y,hy,subset_pay hn he hf⟩

theorem lower_exact (hn : ∀ i, 0 < n i) :
    Lower n E S a b ∧ Lower n E S b a ↔ key n E S a = key n E S b := by
  rw [lower hn,lower hn,equal_below]

theorem higher (hn : ∀ i, 0 < n i) :
    Higher n E S a b ↔ Fewer n E S a b := by
  constructor
  · intro h x hx
    obtain ⟨y,hy,hu⟩ := h (E \ graph n x) sdiff_subset x hx
    refine ⟨y,hy,?_⟩
    intro e he
    obtain ⟨hE,hg⟩ := mem_outcome.mp he
    exact mem_outcome.mpr ⟨hE,by_contra fun ht =>
      hu.not_gt (reward hn (mem_sdiff.mpr ⟨hE,ht⟩) ht hg (fun _ hh => (mem_sdiff.mp hh).2))⟩
  intro h F hf x hx
  obtain ⟨y,hy,he⟩ := h x hx
  exact ⟨y,hy,subset_pay hn he hf⟩

def feasible (n : I → ℕ) (E : Edges I) (S : Finset I) (a : I → ℕ) :=
  E.powerset.filter fun F => ∃ x, Fixed S a x ∧ ∀ e ∈ F, e ∉ graph n x

theorem upper_order (hn : ∀ i, 0 < n i) :
    Higher n E S a b ↔ feasible n E S a ⊆ feasible n E S b := by
  rw [higher hn]
  constructor
  · intro h F hf
    obtain ⟨hF,x,hx,he⟩ := mem_filter.mp hf
    obtain ⟨y,hy,hu⟩ := h x hx
    refine mem_filter.mpr ⟨hF,y,hy,?_⟩
    intro e hh hg
    exact he e hh (mem_outcome.mp (hu (mem_outcome.mpr ⟨mem_powerset.mp hF hh,hg⟩))).2
  intro h x hx
  have hh : E \ graph n x ∈ feasible n E S a :=
    mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,x,hx,fun _ he => (mem_sdiff.mp he).2⟩
  obtain ⟨_,y,hy,he⟩ := mem_filter.mp (h hh)
  refine ⟨y,hy,?_⟩
  intro e hv
  obtain ⟨hm,hg⟩ := mem_outcome.mp hv
  exact mem_outcome.mpr ⟨hm,by_contra fun ht => he _ (mem_sdiff.mpr ⟨hm,ht⟩) hg⟩

theorem acts (hn : ∀ i, 0 < n i) (h : Higher n E S a b) (hx : Fixed S a x) :
    ∃ y, Fixed S b y ∧ ∀ T, T.offDiag ⊆ E → fraction n x T ≤ fraction n y T := by
  obtain ⟨y,hy,he⟩ := (higher hn).mp h x hx
  refine ⟨y,hy,?_⟩
  intro T hh
  have ht : Compact.Nested n T y x := by
    intro i hi j hj hm
    by_cases hk : i=j
    · subst j; exact Nat.ModEq.refl _
    exact (mem_graph _ _ _ _).mp (mem_outcome.mp (he (mem_outcome.mpr
      ⟨hh (mem_offDiag.mpr ⟨hi,hj,hk⟩),(mem_graph _ _ _ _).mpr hm⟩))).2
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Compact.transfer hn ht)) (Nat.cast_nonneg _)

end
end Frontier.Paths
