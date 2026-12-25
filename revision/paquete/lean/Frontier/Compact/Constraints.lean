import Frontier.Private
import Frontier.Observe

/-! Every compatible clique can be imposed simultaneously. -/
namespace Frontier.Compact
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} {n a b : I → ℕ} {s : Finset I}

def Nested (n : I → ℕ) (s : Finset I) (a b : I → ℕ) :=
  ∀ i ∈ s, ∀ j ∈ s, a i ≡ a j [MOD (n i).gcd (n j)] → b i ≡ b j [MOD (n i).gcd (n j)]

theorem simultaneous (hn : ∀ i, 0 < n i)
    (h : ∀ i ∈ s, ∀ j ∈ s, b i ≡ b j [MOD (n i).gcd (n j)]) :
    ∃ x, ∀ i ∈ s, x ≡ b i [MOD n i] := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i t _ ih =>
    obtain ⟨x,hx⟩ := ih (fun j hj k hk => h j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
    let m (j) := (n j).gcd (n i)
    have hl : (spanOf n (∅ ∪ t)).gcd (n i) ∣ spanOf m t := by
      exact gcd_union_cap hn (by simp) (fun j hj => show m j ∣ spanOf m t from dvd_lcm hj)
    rw [empty_union] at hl
    have hg : x ≡ b i [MOD spanOf m t] := by
      apply (agree_lcm (n := m) (s := t)).mp
      intro j hj
      exact ((hx j hj).of_dvd (Nat.gcd_dvd_left _ _)).trans
        (h j (mem_insert_of_mem hj) i (mem_insert_self _ _))
    obtain ⟨y,hy,hyi⟩ := Nat.chineseRemainder' (hg.of_dvd hl)
    refine ⟨y,fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl|hj
    · exact hyi
    · exact (hy.of_dvd (dvd_lcm hj)).trans (hx j hj)

theorem transport (hn : ∀ i, 0 < n i) (h : Nested n s a b) :
    ∃ Y : ℕ → ℕ, ∀ x, ∀ i ∈ s, x ≡ a i [MOD n i] → Y x ≡ b i [MOD n i] := by
  have hh (x : ℕ) : ∃ y, ∀ i ∈ s, x ≡ a i [MOD n i] → y ≡ b i [MOD n i] := by
    let T := s.filter (fun i => x ≡ a i [MOD n i])
    have he (i) (hi : i ∈ T) (j) (hj : j ∈ T) : b i ≡ b j [MOD (n i).gcd (n j)] := by
      obtain ⟨hi,h₁⟩ := mem_filter.mp hi
      obtain ⟨hj,h₂⟩ := mem_filter.mp hj
      exact h i hi j hj ((h₁.symm.of_dvd (Nat.gcd_dvd_left _ _)).trans
        (h₂.of_dvd (Nat.gcd_dvd_right _ _)))
    obtain ⟨y,hy⟩ := simultaneous hn he
    exact ⟨y,fun i hi hx => hy i (mem_filter.mpr ⟨hi,hx⟩)⟩
  exact Classical.axiomOfChoice hh

def area (n : I → ℕ) (s : Finset I) (a : I → ℕ) :=
  (range (spanOf n s)).filter (fun x => ¬ avoids n s a x)

theorem in_area {x : ℕ} :
    x ∈ area n s a ↔ x < spanOf n s ∧ ∃ i ∈ s, x ≡ a i [MOD n i] := by
  simp [area,mem_filter,avoids,Nat.ModEq]

theorem total_area (n : I → ℕ) (s : Finset I) (a : I → ℕ) :
    (clear n s a).card + (area n s a).card = spanOf n s := by
  rw [clear,area,card_filter_add_card_filter_not,card_range]

end
end Frontier.Compact
