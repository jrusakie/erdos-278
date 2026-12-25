import Frontier.Balance.Batch

/-! Logarithmic coordinates for actual placements of the new rows. -/
namespace Frontier.Balance
open Finset
open scoped Classical
noncomputable section
open Barrier Forcing Real
variable {J : Type} [Fintype J] {s t : Finset ℕ} {a : J → ℕ}

def amount (s : Finset ℕ) (b : ℕ → J) (i : J) :=
  ∑ p ∈ s, if b p = i then w p else 0

def raw (s : Finset ℕ) (v : J → ℕ) (b : ℕ → J) (i : J) : ℝ :=
  log (2*(v i:ℝ)) - amount s b i

omit [Fintype J] in
theorem raw_congr (v : J → ℕ) {b c : ℕ → J} (h : ∀ p ∈ s, b p = c p) :
    raw s v b = raw s v c := by
  funext i
  simp only [raw,amount]
  congr 1
  exact sum_congr rfl fun p hp => by rw [h p hp]

theorem raw_sum (v : J → ℕ) (b : ℕ → J) :
    ∑ i, raw s v b i = (∑ i, log (2*(v i:ℝ))) - ∑ p ∈ s, w p := by
  unfold raw amount
  rw [sum_sub_distrib,sum_comm (s := univ) (t := s)]
  simp

omit [Fintype J] in
theorem raw_union (hs : Disjoint s t) (v : J → ℕ) (b : ℕ → J) (i : J) :
    raw (s ∪ t) v b i = raw s v b i - amount t b i := by
  rw [raw,raw,amount,amount,amount,sum_union hs,sub_add_eq_sub_sub]

theorem skip (ha : ∀ i, a i ∉ s) : Disjoint s (univ.image a) := by
  refine disjoint_left.mpr fun p hp hm => ?_
  obtain ⟨i,_,rfl⟩ := mem_image.mp hm
  exact ha i hp

theorem raw_step (hi : Function.Injective a) (ha : ∀ i, a i ∉ s) (v : J → ℕ)
    (b : ℕ → J) (r : J → ℝ) :
    Moves r (fun i => r i - w (a i)) (raw s v b) (raw (s ∪ univ.image a) v b) (b ∘ a) := by
  intro i
  rw [raw_union (skip ha) v b,amount,sum_image (fun _ _ _ _ hh => hi hh)]
  unfold pack
  rw [sum_sub_distrib,sum_filter (f := fun j => w (a j))]
  simp only [Function.comp_apply]
  ring

theorem raw_extend (hi : Function.Injective a) (ha : ∀ i, a i ∉ s) (v : J → ℕ)
    (b : ℕ → J) :
    ∃ c, raw (s ∪ univ.image a) v c = fun i => raw s v b i - w (a i) := by
  let c := Function.extend a id b
  have he : raw s v c = raw s v b := by
    refine raw_congr _ fun p hp => Function.extend_apply' _ _ _ ?_
    rintro ⟨i,rfl⟩
    exact ha i hp
  refine ⟨c,funext fun i => ?_⟩
  rw [raw_union (skip ha),he,amount,sum_image (fun _ _ _ _ hh => hi hh)]
  simp [c,hi.extend_apply]

end
end Frontier.Balance
