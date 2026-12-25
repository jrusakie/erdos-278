import Frontier.Bags.Permute

/-! Repaint all rows below a separator using one permutation
per source prefix. Each permutation depends on the shared rows only. -/
namespace Frontier.Bags
open Finset Sieve
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c : I → ℕ} {S A B U V : Finset I}
variable {F K : Finset (Finset I)} {i j : I} {d r p q t h w : ℕ}

theorem maps_letter (hp : 0 < p) (hS : Equal d S a b) (hi : i ∈ S) (ht : p^(t+1) ∣ d) :
    permute hp S a b i t = letter p t (b i) := by
  let l := (group S a p t i).toList
  have hh (u) (hu : u ∈ l) (v) (hv : v ∈ l) :
      readAt hp a t u = readAt hp a t v ↔ readAt hp b t u = readAt hp b t v := by
    obtain ⟨hu₁,hu₂⟩ := mem_filter.mp (mem_toList.mp hu)
    obtain ⟨hv₁,hv₂⟩ := mem_filter.mp (mem_toList.mp hv)
    have ha := hu₂.trans hv₂.symm
    have hg : p^t ∣ d := (pow_dvd_pow _ (Nat.le_succ t)).trans ht
    have hb := (hS u hu₁ v hv₁ _ hg hg).mp ha
    have he := hS u hu₁ v hv₁ _ ht ht
    rw [successive hp,successive hp,and_iff_right ha,and_iff_right hb] at he
    exact ⟨fun h => Fin.ext (he.mp (congrArg Fin.val h)),fun h => Fin.ext (he.mpr (congrArg Fin.val h))⟩
  have hu : i ∈ l := mem_toList.mpr (mem_filter.mpr ⟨hi,Nat.ModEq.refl _⟩)
  exact congrArg Fin.val (maps l hh i hu)

def reword (hp : 0 < p) (h : ℕ) (S : Finset I) (a b : I → ℕ) (i : I) :=
  word p (permute hp S a b i) h

theorem agree (hp : 0 < p) (hS : Equal d S a b) (hi : i ∈ S) (ht : p^t ∣ d) (hu : t ≤ h) :
    reword hp h S a b i ≡ b i [MOD p^t] := by
  induction t with
  | zero => rw [pow_zero]; exact Nat.modEq_one
  | succ t ih =>
    rw [successive hp]
    exact ⟨ih ((pow_dvd_pow _ (Nat.le_succ t)).trans ht) (by omega),
      (digit hp (short hp S a b i) hu).trans (maps_letter hp hS hi ht)⟩

theorem moving (hp : 0 < p) (S : Finset I) (a b : I → ℕ) (i j : I) (hu : t ≤ h) :
    a i ≡ a j [MOD p^t] ↔ reword hp h S a b i ≡ reword hp h S a b j [MOD p^t] := by
  induction t with
  | zero => simp [Nat.ModEq,Nat.mod_one]
  | succ t ih =>
    rw [successive hp,successive hp,← ih (by omega)]
    refine and_congr_right (fun ha => ?_)
    rw [reword,reword,digit hp (short hp S a b i) hu,digit hp (short hp S a b j) hu]
    exact (same_letter hp S b ha).symm

end
end Frontier.Bags
