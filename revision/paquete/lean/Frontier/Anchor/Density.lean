import Frontier.Anchor.Closed
import Frontier.Maximum

/-! A density and witnesses directly from the product formula. -/
namespace Frontier.Anchor
open Finset Orbit
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
open Filter CongruenceCovering
variable [Fintype I] {D : Finset ℕ} {G : ℕ → Finset I} {H : Finset I}

def density (n : I → ℕ) (H : Finset I) (d : ℕ) (D : Finset ℕ) (G : ℕ → Finset I) : ℝ :=
  ((period n - result n univ H d D G : ℕ) : ℝ) / period n

theorem attained (hp : Private n univ d) (hf : Frame n univ d D G)
    (h : Shape n univ d D H) (ha : ∀ q ∈ D, Disjoint (G q) H) :
    HasNatDensity {x : ℕ | Covered n (fun i => (place n d D G i : ℤ)) x} (density n H d D G) := by
  have he := (closed hp hf h ha).1
  rw [clear_size] at he
  have hh := lift_complement n (place n d D G)
  rw [he] at hh
  rw [density,← Nat.eq_sub_of_add_eq hh]
  exact limits hp.pos _

theorem maximum (hp : Private n univ d) (hf : Frame n univ d D G)
    (h : Shape n univ d D H) (ha : ∀ q ∈ D, Disjoint (G q) H) :
    IsGreatest {δ : ℝ | ∃ a : I → ℤ, HasNatDensity {x : ℕ | Covered n a x} δ}
      (density n H d D G) := by
  refine ⟨⟨_,attained hp hf h ha⟩,?_⟩
  rintro δ ⟨b,hb⟩
  have hc := tally_complement (reduce_iff hp.pos b)
  have he := (closed hp hf h ha).2 (reduce n b)
  rw [clear_size] at he
  rw [← tendsto_nhds_unique (limits hp.pos b) hb,density]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
  omega

theorem equality (hp : Private n univ d) (hf : Frame n univ d D G)
    (h : Shape n univ d D H) (ha : ∀ q ∈ D, Disjoint (G q) H) (b : I → ℤ) :
    HasNatDensity {x : ℕ | Covered n b x} (density n H d D G) ↔
      Target n univ d D G (reduce n b) := by
  rw [← (classify hp hf _).2]
  have hc := tally_complement (reduce_iff hp.pos b)
  have he := closed hp hf h ha
  have hl := limits hp.pos b
  have ho : 0 < (period n : ℝ) := Nat.cast_pos.mpr (span_pos hp.pos _)
  constructor
  · intro hm
    have hh := (div_left_inj' ho.ne').mp (tendsto_nhds_unique hl hm)
    have hx : count n b = period n - result n univ H d D G := by exact_mod_cast hh
    intro a
    have hh' := he.2 a
    have hg := he.2 (reduce n b)
    rw [clear_size] at hg ⊢
    omega
  intro ht
  have ha' := (ht _).trans_eq he.1
  have hh := he.2 (reduce n b)
  rw [clear_size] at ha' hh
  have hv : count n b = period n - result n univ H d D G := by omega
  rw [density,← hv]
  exact hl

end
end Frontier.Anchor
