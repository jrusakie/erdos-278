import Frontier.Distinct.Moduli

/-! Exact number of choices on the private coordinates, including
the discount for every digit fixed by a reader. -/
namespace Frontier.Detection
open Finset Grid
open scoped Classical
noncomputable section

variable {C : Type} [DecidableEq C] [Fintype C]
variable {p a t : C → ℕ} {y : ℕ}

def options (p a t : C → ℕ) (y : ℕ) (i : C) :=
  if a i = y then (range (p i)).erase (t i) else range (p i)

def available (p a t : C → ℕ) (y : ℕ) := Fintype.piFinset (options p a t y)

def matchAt (s : Finset C) (w z : C → ℕ) := ∀ i ∈ s, z i = w i

def caught (p a t : C → ℕ) (y : ℕ) (s : Finset C) (w : C → ℕ) :=
  ((available p a t y).filter (matchAt s w)).card

omit [DecidableEq C] [Fintype C] in
theorem letters (ht : ∀ i, t i < p i) (a : C → ℕ) (y : ℕ) (i : C) :
    (options p a t y i).card = letter p a y i := by
  unfold options letter
  split
  · rw [card_erase_of_mem (mem_range.mpr (ht i)),card_range]
  · exact card_range _

theorem available_card (ht : ∀ i, t i < p i) (a : C → ℕ) (y : ℕ) :
    (available p a t y).card = weight p a y := by
  rw [available,Fintype.card_piFinset,weight]
  exact prod_congr rfl fun i _ => letters ht a y i

theorem available_iff {z : C → ℕ} :
    z ∈ available p a t y ↔ z ∈ box p ∧ (∀ i, a i = y → z i ≠ t i) := by
  simp only [available,box,Fintype.mem_piFinset]
  constructor
  · intro h
    constructor
    · intro i
      specialize h i
      unfold options at h
      split at h
      · exact (mem_erase.mp h).2
      · exact h
    · intro i hi
      have hh := h i
      rw [options,ite_eq_left hi] at hh
      exact (mem_erase.mp hh).1
  · rintro ⟨h,h'⟩ i
    unfold options
    split
    next hi => exact mem_erase.mpr ⟨h' i hi,h i⟩
    · exact h i

def restricted (p a t : C → ℕ) (y : ℕ) (s : Finset C) (w : C → ℕ) (i : C) :=
  if i ∈ s then ({w i} : Finset ℕ) else options p a t y i

theorem caught_subset (p a t : C → ℕ) (y : ℕ) (s : Finset C) (w : C → ℕ) :
    (available p a t y).filter (matchAt s w) ⊆ Fintype.piFinset (restricted p a t y s w) := by
  intro z hz
  obtain ⟨ha,hb⟩ := mem_filter.mp hz
  apply Fintype.mem_piFinset.mpr
  intro i
  unfold restricted
  split
  next hi => exact mem_singleton.mpr (hb i hi)
  · exact Fintype.mem_piFinset.mp ha _

theorem caught_eq (hp : ∀ i, 1 < p i) (a : C → ℕ) (y : ℕ) (s : Finset C) :
    (available p a (fun _ => 0) y).filter (matchAt s (fun _ => 1)) =
      Fintype.piFinset (restricted p a (fun _ => 0) y s (fun _ => 1)) := by
  apply Subset.antisymm (caught_subset _ _ _ _ _ _)
  intro z hz
  have he (i : C) (hi : i ∈ s) : z i = 1 := by
    have hh := Fintype.mem_piFinset.mp hz i
    rw [restricted,ite_eq_left hi] at hh
    exact mem_singleton.mp hh
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,he⟩
  intro i
  by_cases hi : i ∈ s
  · rw [he i hi,options]
    split
    · exact mem_erase.mpr ⟨one_ne_zero,mem_range.mpr (hp i)⟩
    · exact mem_range.mpr (hp i)
  · have hh := Fintype.mem_piFinset.mp hz i
    rwa [restricted,ite_eq_right hi] at hh

theorem restricted_card (ht : ∀ i, t i < p i) (a : C → ℕ) (y : ℕ) (s : Finset C) (w : C → ℕ) :
    piece p s * (Fintype.piFinset (restricted p a t y s w)).card = restored p a y s := by
  have hs : piece p s = ∏ i : C, if i ∈ s then p i else 1 := by
    rw [← prod_filter,filter_mem_eq_inter,univ_inter]
    rfl
  rw [hs,Fintype.card_piFinset,← prod_mul_distrib,restored]
  apply prod_congr rfl
  intro i _
  unfold restricted
  by_cases h : i ∈ s <;> simp only [h,ite_true,ite_false,card_singleton,mul_one,one_mul,
    letters ht]

theorem caught_le (ht : ∀ i, t i < p i) (a : C → ℕ) (y : ℕ) (s : Finset C) (w : C → ℕ) :
    piece p s * caught p a t y s w ≤ restored p a y s :=
  (Nat.mul_le_mul_left _ (card_le_card (caught_subset _ _ _ _ _ _))).trans_eq
    (restricted_card ht _ _ _ _)

theorem caught_exact (hp : ∀ i, 1 < p i) (a : C → ℕ) (y : ℕ) (s : Finset C) :
    piece p s * caught p a (fun _ => 0) y s (fun _ => 1) = restored p a y s := by
  rw [caught,caught_eq hp]
  exact restricted_card (fun i => Nat.zero_lt_of_lt (hp i)) _ _ _ _

theorem marker_count {m M : ℕ} (hm : 0 < m) (hd : m ∣ M) (b : ℕ) :
    ∑ k ∈ range M, (if k ≡ b [MOD m] then 1 else 0) = M / m :=
  constant_project hd (Nat.mod_lt b hm)

end
end Frontier.Detection
