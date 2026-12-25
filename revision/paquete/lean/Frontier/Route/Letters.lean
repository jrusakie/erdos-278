import Frontier.Route.Rectangle

/-! Gathering the letters of one digit by successive rectangle moves. -/
namespace Frontier.Route
open Finset
open scoped Classical
noncomputable section

def squash (k x : ℕ) := if x ≤ k then 0 else x

theorem pair (k x y : ℕ) :
    squash k x = squash k y ↔
      squash (k+1) x = squash (k+1) y ∧
        ¬(x ≤ k ∧ y = k+1 ∨ y ≤ k ∧ x = k+1) := by
  unfold squash
  split_ifs <;> omega

variable {I : Type*}

def gated (G : Mask I) (A : I → Prop) (y : I → ℕ) : Mask I :=
  fun i j => G i j ∧ (A i → A j → y i = y j)

variable [Fintype I] {n : I → ℕ} {p : ℕ}

theorem merge (G : Mask I) (A : I → Prop) (y : I → ℕ) (k : ℕ) :
    let U := univ.filter (fun i => A i ∧ y i ≤ k)
    let V := univ.filter (fun i => A i ∧ y i = k+1)
    Disjoint U V ∧ gated G A (squash k ∘ y) = cut (gated G A (squash (k+1) ∘ y)) U V := by
  dsimp only
  constructor
  · intro s hs ht i hi
    have := (mem_filter.mp (hs hi)).2.2
    have := (mem_filter.mp (ht hi)).2.2
    omega
  · funext i j
    apply propext
    simp only [gated,cut,Function.comp_apply,mem_filter,mem_univ,true_and]
    rw [pair k]
    tauto

theorem gather (hn : ∀ i, 0 < n i) (hp : 0 < p) (G : Mask I) (A : I → Prop)
    (real : ∀ y : I → ℕ, (∀ i, y i < p) → ∃ a, gated G A y = graph n a)
    (y : I → ℕ) (hy : ∀ i, y i < p) : Path n (gated G A y) G := by
  have hh (k : ℕ) : Path n (gated G A y) (gated G A (squash k ∘ y)) := by
    induction k with
    | zero =>
      have he : squash 0 ∘ y = y := by
        funext i
        simp only [Function.comp_apply,squash]
        split <;> omega
      rw [he]
    | succ k ih =>
      have he (i) : (squash (k+1) ∘ y) i < p := by
        simp only [Function.comp_apply,squash]
        split
        · exact hp
        · exact hy i
      obtain ⟨a,ha⟩ := real _ he
      obtain ⟨hd,hf⟩ := merge G A y k
      apply ih.trans
      rw [hf,ha]
      exact rectangle hn a hd
  have hf : gated G A (squash p ∘ y) = G := by
    funext i j
    simp [gated,squash,(hy i).le,(hy j).le]
  have h := hh p
  rwa [hf] at h

end
end Frontier.Route
