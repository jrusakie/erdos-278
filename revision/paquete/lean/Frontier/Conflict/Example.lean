import Frontier.Conflict.Fixed
import Frontier.Conflict.Blocker
import Frontier.Conflict.Queries

/-! Legal compression with a reoptimized suffix fails if the old
high digits are frozen. Distinct moduli 4 and 12 already suffice. -/
namespace Frontier.Conflict
open Finset Peel
open scoped Classical
noncomputable section

def two (i : Bool) : ℕ := if i then 12 else 4

def offset (i : Bool) : ℕ := if i then 1 else 0

theorem two_pos (i) : 0 < two i := by cases i <;> decide

theorem free_pair (x : Bool → ℕ) : key two 2 x = ∅ := by
  rw [key_eq two_pos,vacuum]
  refine ⟨offset,?_⟩
  rintro ⟨i,j⟩ he hm
  have hh := (mem_offDiag.mp (mem_remain.mp he).1).2.2
  have hh' := (mem_graph _ _ _ _).mp hm
  cases i <;> cases j
  · exact hh rfl
  · exact (by decide : ¬offset false ≡ offset true [MOD (rest two 2 false).gcd (rest two 2 true)]) hh'
  · exact (by decide : ¬offset true ≡ offset false [MOD (rest two 2 true).gcd (rest two 2 false)]) hh'
  exact hh rfl

theorem baseline {I : Type*} [Fintype I] {n : I → ℕ} {d : ℕ} (hn : ∀ i, 0 < n i)
    (hd : 0 < d) {i j : I} (hne : i ≠ j) (x : I → ℕ) :
    build n d x (fun _ => 0) i ≡ build n d x (fun _ => 0) j [MOD (n i).gcd (n j)] ↔
      (i,j) ∈ state n d x := by
  have hu : (i,j) ∈ (univ : Finset I).offDiag := by simp [hne]
  rw [← mem_graph]
  have he := split (G:=univ.offDiag) hn hd x (fun _ => 0)
  have hm := Finset.ext_iff.mp he (i,j)
  rw [mem_outcome,mem_outcome,mem_graph _ (fun _ => 0)] at hm
  simpa only [state,hu,true_and, Nat.ModEq.refl, and_true] using hm

theorem frozen_loss {I : Type*} [Fintype I] {n : I → ℕ} {d : ℕ} (hn : ∀ i, 0 < n i)
    (hd : 0 < d) {x y : I → ℕ} {i j : I} (hne : i ≠ j)
    (h₀ : (i,j) ∈ state n d x) (h₁ : (i,j) ∉ state n d y) :
    fraction n (build n d x (fun _ => 0)) {i,j} <
    fraction n (build n d y (fun _ => 0)) {i,j} := by
  have hw := baseline hn hd hne
  have he := separate_best (i:=i) (j:=j) hn ((hw y).not.mpr h₁) (build n d x (fun _ => 0))
  exact lt_of_not_ge (fun hl => (he.2.mp hl) ((hw x).mpr h₀))

theorem bool_all [DecidableEq Bool] : ({false,true} : Finset Bool) = univ := by
  ext i
  cases i <;> simp

theorem strict_example :
    Scores two 2 (fun _ => 0) offset ∧ Scores two 2 offset (fun _ => 0) ∧
    ¬ state two 2 (fun _ => 0) ⊆ state two 2 offset ∧
    fraction two (build two 2 (fun _ => 0) (fun _ => 0)) univ <
      fraction two (build two 2 offset (fun _ => 0)) univ := by
  have hd : 0 < 2 := by decide
  have h := queries (x:=fun _ => 0) (y:=offset) two_pos hd
  have ht := queries (x:=offset) (y:=fun _ => 0) two_pos hd
  have h₀ : (false,true) ∈ state two 2 (fun _ => 0) :=
    mem_remain.mpr ⟨by simp,Nat.ModEq.refl _⟩
  have h₁ : (false,true) ∉ state two 2 offset :=
    fun h => (by decide : ¬offset false ≡ offset true [MOD ((two false).gcd (two true)).gcd 2])
      (mem_remain.mp h).2
  refine ⟨h.1.mpr (by rw [free_pair,free_pair]),ht.1.mpr (by rw [free_pair,free_pair]),
    fun hs => h₁ (hs h₀),?_⟩
  have hl := frozen_loss two_pos hd (by decide : false ≠ true) h₀ h₁
  rw [@bool_all (fun _ _ => Classical.propDecidable _)] at hl
  exact hl

end
end Frontier.Conflict
