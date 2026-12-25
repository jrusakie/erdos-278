import Frontier.Peel.Samples

/-! A sum of two-row covered densities can test all the separations
of any one placement simultaneously. -/
namespace Frontier.Peel
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {n a b : I → ℕ}

def tests (n a : I → ℕ) :=
  ((univ : Edges I).filter fun e =>
    ¬ a e.1 ≡ a e.2 [MOD (n e.1).gcd (n e.2)]).image fun e => ({e.1,e.2} : Finset I)

def joint (n a : I → ℕ) (F : Finset (Finset I)) (w : Finset I → ℝ) :=
  ∑ s ∈ F, w s * fraction n a s

theorem two_only (n a : I → ℕ) {s : Finset I} (h : s ∈ tests n a) : s.card = 2 := by
  obtain ⟨⟨i,j⟩,hm,rfl⟩ := mem_image.mp h
  have he : ¬ a i ≡ a j [MOD (n i).gcd (n j)] := (mem_filter.mp hm).2
  have hi : i ≠ j := by rintro rfl; exact he (Nat.ModEq.refl _)
  exact card_pair hi

theorem samples (hn : ∀ i, 0 < n i) (h : Compact.Nested n univ b a) (s : Finset I) :
    fraction n a s ≤ fraction n b s :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Compact.transfer hn
    (fun i _ j _ he => h i (mem_univ _) j (mem_univ _) he))) (Nat.cast_nonneg _)

theorem weighted (hn : ∀ i, 0 < n i) (h : Compact.Nested n univ b a)
    (F : Finset (Finset I)) {w : Finset I → ℝ} (hw : ∀ s ∈ F, 0 ≤ w s) :
    joint n a F w ≤ joint n b F w :=
  sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (samples hn h _) (hw s hs)

theorem expose (hn : ∀ i, 0 < n i) (a b : I → ℕ) :
    (∑ s ∈ tests n a, fraction n a s) ≤ (∑ s ∈ tests n a, fraction n b s) ↔
      Compact.Nested n univ b a := by
  refine ⟨?_,fun h => sum_le_sum fun s _ => samples hn h s⟩
  intro h i _ j _ he
  by_contra ht
  have hs : ({i,j} : Finset I) ∈ tests n a :=
    mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩
  apply h.not_gt
  apply sum_lt_sum _ ⟨{i,j},hs,lt_of_not_ge (fun hl => ((separate_best hn ht b).2.mp hl) he)⟩
  intro s hm
  obtain ⟨⟨k,l⟩,hk,rfl⟩ := mem_image.mp hm
  exact (separate_best (i:=k) (j:=l) hn (mem_filter.mp hk).2 b).1

theorem all_samples (hn : ∀ i, 0 < n i) (a b : I → ℕ) :
    (∀ s : Finset I, fraction n a s ≤ fraction n b s) ↔ Compact.Nested n univ b a :=
  ⟨fun h => (expose hn a b).mp (sum_le_sum (fun s _ => h s)),samples hn⟩

end
end Frontier.Peel
