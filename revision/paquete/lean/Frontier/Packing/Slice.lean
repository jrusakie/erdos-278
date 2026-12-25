import Frontier.Packing.Tile

/-! Any nonnegative integral cost function is allowed at the old points. -/
namespace Frontier.Packing
open Finset
open scoped Classical
noncomputable section
variable {D q m : ℕ} {a c F : Vector} {s : Finset ℕ}

def total (q : ℕ) (F : Vector) := ∑ x ∈ range q, F x

def saved (q m : ℕ) (F : Vector) (r : ℕ) :=
  ∑ x ∈ range q, if x ≡ r [MOD m] then F x else 0

def left (q m : ℕ) (F : Vector) (r : ℕ) :=
  ∑ x ∈ range q, if ¬ x ≡ r [MOD m] then F x else 0

theorem balance (q m : ℕ) (F : Vector) (r : ℕ) :
    left q m F r + saved q m F r = total q F := by
  rw [left,saved,total,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by by_cases h : x ≡ r [MOD m] <;> simp [h]

theorem largest (q : ℕ) (hm : 0 < m) (F : Vector) :
    ∃ r, ∀ b, saved q m F b ≤ saved q m F r := by
  obtain ⟨r,_,h⟩ := exists_max_image (range m) (saved q m F) ⟨0,mem_range.mpr hm⟩
  refine ⟨r,fun b => ?_⟩
  have he : saved q m F b = saved q m F (b%m) := by
    unfold saved
    apply sum_congr rfl
    intro x _
    exact if_congr (by simp only [Nat.ModEq,Nat.mod_mod]) rfl rfl
  exact he.trans_le (h _ (mem_range.mpr (Nat.mod_lt _ hm)))

def missed (m : ℕ) (s : Finset ℕ) (a c : Vector) (x z : ℕ) :=
  ∀ t ∈ s, ¬ (x ≡ a t [MOD m] ∧ z ≡ c t [MOD t])

def cost (q D m : ℕ) (s : Finset ℕ) (F a c : Vector) :=
  ∑ z ∈ range D, ∑ x ∈ range q, if missed m s a c x z then F x else 0

theorem reference (q D m : ℕ) (s : Finset ℕ) (F c : Vector) (r : ℕ) :
    cost q D m s F (fun _ => r) c ≤ D * left q m F r + total q F * holes D s c := by
  have he : D * left q m F r = ∑ _ ∈ range D, left q m F r := by simp
  rw [cost,he,holes,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro z _
  by_cases hz : avoids id s c z
  · rw [free,ite_eq_left hz,mul_one]
    exact le_trans (sum_le_sum (g := F) (fun x _ => by split <;> simp)) (Nat.le_add_left _ _)
  · rw [free,ite_eq_right hz,mul_zero,add_zero,left]
    unfold avoids at hz
    push Not at hz
    obtain ⟨t,ht,ht'⟩ := hz
    apply sum_le_sum
    intro x _
    by_cases h : missed m s (fun _ => r) c x z
    · have h' : ¬ x ≡ r [MOD m] := fun hx => h _ ht ⟨hx,ht'⟩
      rw [ite_eq_left h,ite_eq_left h']
    · rw [ite_eq_right h]
      exact Nat.zero_le _

end
end Frontier.Packing
