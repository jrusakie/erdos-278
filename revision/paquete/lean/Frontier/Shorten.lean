import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! A small integral separator by simultaneous rounding. A finite
a priori bound suffices here. No LP solver, determinants or real
separation theorem are needed. -/
namespace Frontier.Separation
open Finset
open scoped Classical
noncomputable section

def bins (n B : ℕ) := 2*n*B+2
def cutoff (n B : ℕ) := bins n B * bins n B ^ n

def trim (i j b x : ℕ) := x - (j*x)/b + (i*x)/b

theorem near {N i j : ℕ} (hN : 0 < N) (h : i/N = j/N) : i ≤ j + N ∧ j ≤ i + N := by
  have hi := Nat.div_add_mod i N
  have hj := Nat.div_add_mod j N
  rw [h] at hi
  have h₁ := Nat.mod_lt i hN
  have h₂ := Nat.mod_lt j hN
  omega

theorem trim_lemma {N b i j : ℕ} (hN : 0 < N) (hNb : N < b) (hi : i < j)
    (hj : j ≤ N) (x : ℕ) (he : (i*x % b)/N = (j*x % b)/N) :
    trim i j b x ≤ x ∧ (b ≤ x → trim i j b x < x) ∧
    b * trim i j b x ≤ (b-j+i)*x + N ∧ (b-j+i)*x ≤ b * trim i j b x + N := by
  have hc : j ≤ b := hj.trans hNb.le
  have hjx : j*x ≤ b*x := Nat.mul_le_mul_right _ hc
  have h₁ : j*x/b ≤ x := Nat.div_le_of_le_mul hjx
  have h₂ : i*x/b ≤ j*x/b := Nat.div_le_div_right (Nat.mul_le_mul_right _ hi.le)
  have he₁ := Nat.div_add_mod (i*x) b
  have he₂ := Nat.div_add_mod (j*x) b
  have h₃ := near hN he
  have ha : b * trim i j b x ≤ (b-j+i)*x + N ∧
      (b-j+i)*x ≤ b * trim i j b x + N := by
    rw [trim,Nat.mul_add,Nat.mul_sub,Nat.add_mul,Nat.sub_mul]
    omega
  refine ⟨by unfold trim; omega,?_,ha⟩
  intro hx
  have h₄ : (b-j+i)+1 ≤ b := by omega
  have h₅ := Nat.mul_le_mul_right x h₄
  rw [Nat.add_mul, Nat.one_mul] at h₅
  exact Nat.lt_of_mul_lt_mul_left (by omega : b * trim i j b x < b*x)

variable {J : Type*} [Fintype J]

theorem pigeon (W : ℕ) (hW : 0 < W) (w : J → ℕ) :
    let N := W ^ Fintype.card J
    let b := W*N
    ∃ i j : ℕ, i < j ∧ j ≤ N ∧ ∀ t, (i*w t % b)/N = (j*w t % b)/N := by
  classical
  let N := W ^ Fintype.card J
  let b := W*N
  let f := fun i : ℕ => fun t : J => (i*w t % b)/N
  let S := Fintype.piFinset (fun _t : J => range W)
  have hN : 0 < N := pow_pos hW _
  have hb : 0 < b := Nat.mul_pos hW hN
  have ht : Set.MapsTo f (↑(range (N+1))) (↑S) := by
    intro i _
    exact Fintype.mem_piFinset.mpr fun t =>
      mem_range.mpr ((Nat.div_lt_iff_lt_mul hN).mpr (Nat.mod_lt _ hb))
  have hs : S.card < (range (N+1)).card := by simp [S,N]
  obtain ⟨i,hi,j,hj,hij,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hs ht
  rcases lt_or_gt_of_ne hij with h|h
  · exact ⟨i,j,h,mem_range_succ_iff.mp hj,congrFun he⟩
  · exact ⟨j,i,h,mem_range_succ_iff.mp hi,congrFun he.symm⟩

def dot (w f : J → ℕ) := ∑ t, w t * f t

theorem weight_error {B b K N : ℕ} {w w' f : J → ℕ} (hf : ∀ t, f t ≤ B)
    (h : ∀ t, b * w' t ≤ K * w t + N) :
    b * dot w' f ≤ K * dot w f + Fintype.card J * (N * B) := by
  unfold dot
  have he : Fintype.card J * (N * B) = ∑ _t : J, N*B := by simp
  rw [mul_sum, mul_sum, he, ← sum_add_distrib]
  apply sum_le_sum
  intro t _
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  apply le_trans (Nat.mul_le_mul_right _ (h t))
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hf t)) _

/-- If a weight exceeds the cutoff, shorten the whole separating vector.
All strict inequalities between bounded columns survive the same rounding. -/
theorem shorter {B : ℕ} {w : J → ℕ}
    (hw : ∃ t, cutoff (Fintype.card J) B ≤ w t) :
    ∃ w' : J → ℕ, (∑ t, w' t) < ∑ t, w t ∧
      ∀ f g : J → ℕ, (∀ t, f t ≤ B) → (∀ t, g t ≤ B) →
        dot w f < dot w g → dot w' f < dot w' g := by
  let n := Fintype.card J
  let W := bins n B
  let N := W^n
  let b := W*N
  have hW : 0 < W := Nat.succ_pos _
  have hN : 0 < N := pow_pos hW _
  have hb : b = 2*(n*(N*B))+2*N := by unfold b W bins; ring
  have hNb : N < b := by omega
  obtain ⟨i,j,hi,hj,he⟩ := pigeon W hW w
  let K := b-j+i
  let w' := fun t => trim i j b (w t)
  have ht (t : J) : w' t ≤ w t ∧ (b ≤ w t → w' t < w t) ∧
      b * w' t ≤ K * w t + N ∧ K * w t ≤ b * w' t + N :=
    trim_lemma hN hNb hi hj _ (he t)
  refine ⟨w',?_,?_⟩
  · obtain ⟨t,h⟩ := hw
    exact sum_lt_sum (fun t _ => (ht t).1) ⟨t,mem_univ t,(ht t).2.1 h⟩
  · intro f g hf hg hfg
    have hu := weight_error hf (fun t => (ht t).2.2.1)
    have hl := weight_error hg (fun t => (ht t).2.2.2)
    have hh := Nat.mul_le_mul_left K (show dot w f + 1 ≤ dot w g from hfg)
    rw [Nat.mul_add,Nat.mul_one] at hh
    have hk : 2*(n*(N*B)) < K := by
      change j ≤ N at hj
      unfold K
      omega
    change b * dot w' f ≤ K * dot w f + n * (N * B) at hu
    change K * dot w g ≤ b * dot w' g + n * (N * B) at hl
    exact Nat.lt_of_mul_lt_mul_left (by omega : b*dot w' f < b*dot w' g)

theorem bounded {B : ℕ} {K : Type*} {f : J → ℕ} {g : K → J → ℕ}
    (hf : ∀ t, f t ≤ B) (hg : ∀ k t, g k t ≤ B)
    (h : ∃ w, ∀ k, dot w f < dot w (g k)) :
    ∃ w, (∀ t, w t < cutoff (Fintype.card J) B) ∧ ∀ k, dot w f < dot w (g k) := by
  let good := fun n => ∃ w, (∑ t, w t) = n ∧ ∀ k, dot w f < dot w (g k)
  have hh : ∃ n, good n := by
    obtain ⟨w,hw⟩ := h
    exact ⟨_,w,rfl,hw⟩
  obtain ⟨w,hw,he⟩ := Nat.find_spec hh
  refine ⟨w,?_,he⟩
  by_contra! hlarge
  obtain ⟨u,hu,hu'⟩ := shorter hlarge
  rw [hw] at hu
  exact (not_lt_of_ge (Nat.find_min' hh
    ⟨u,rfl,fun k => hu' f (g k) hf (hg k) (he k)⟩)) hu

end
end Frontier.Separation
