import Frontier.Linear

/-! Equality of the reoptimized values is already rigid on the live
coordinates. Equality of the unordered multisets of counts is insufficient. -/
namespace Frontier
open Finset
open scoped Classical
noncomputable section

def Equivalent (d : ℕ) (v u : Vector) :=
  ∃ f, Carries d v u f ∧ (∀ z ∈ live d v, u (f z) = v z) ∧
    ∀ x ∈ live d v, ∀ z ∈ live d v, ∀ e, e ∣ d → f x ≡ f z [MOD e] → x ≡ z [MOD e]

namespace Relabel
variable {d : ℕ} {u v : Vector} {f : ℕ → ℕ}

theorem fewer (hd : 0 < d) (h : PriceLe d {u} v) : (live d u).card ≤ (live d v).card := by
  obtain ⟨_,rfl,φ,hφ,_⟩ := force hd h (∅ : Finset ℕ) (fun _ => ∅) (by simp)
  exact smaller hd hφ

theorem lighter (h : PriceLe d {u} v) : (∑ z ∈ live d u, u z) ≤ ∑ z ∈ live d v, v z := by
  obtain ⟨_,rfl,φ,hφ⟩ := h 1 (fun _ => ∅) (by simp [Legal])
  simpa [invoice,on_live,Miss] using hφ

def energy (d : ℕ) (u : Vector) := ∑ x ∈ live d u, u x * u x

theorem large_dot (hd : 0 < d) (h : PriceLe d {u} v) (k : PriceLe d {v} u) :
    ∃ f, Carries d v u f ∧ energy d v ≤ ∑ x ∈ live d v, v x * u (f x) := by
  let A := ∑ z ∈ live d v, v z
  have hh (g : ℕ → ℕ) :
      (∑ z ∈ live d v, (A - v z) * g z) + (∑ z ∈ live d v, v z * g z)
        = A * ∑ z ∈ live d v, g z := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun z hz => ?_
    have he : v z ≤ A := single_le_sum (f := v) (fun _ _ => Nat.zero_le _) hz
    rw [← Nat.add_mul,Nat.sub_add_cancel he]
  obtain ⟨u,rfl,f,hf,hle⟩ := extract hd h (by rintro _ rfl; exact fewer hd k) (fun z => A-v z)
  refine ⟨f,hf,?_⟩
  have h₁ := hh v
  have h₂ := hh (fun z => u (f z))
  rw [← reindex (g := u) hf, le_antisymm (lighter h) (lighter k)] at h₂
  unfold energy
  omega

theorem sq_le (x y : ℕ) : 2 * (x*y) ≤ x*x + y*y ∧ (2 * (x*y) = x*x + y*y → x = y) := by
  have hd (a b : ℕ) (hb : a ≤ b) :
      2 * (a*b) ≤ a*a + b*b ∧ (2 * (a*b) = a*a + b*b → a = b) := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hb
    rw [show a*a + (a+m)*(a+m) = 2*(a*(a+m)) + m*m by ring]
    exact ⟨Nat.le_add_right _ _,fun h => by
      have hh : m*m = 0 := by omega
      simp only [Nat.mul_eq_zero, or_self] at hh
      omega⟩
  rcases le_total x y with h|h
  · exact hd _ _ h
  · rw [Nat.mul_comm x y,Nat.add_comm (x*x), @eq_comm _ x]
    exact hd _ _ h

theorem dot (h : Carries d v u f) :
    2 * (∑ z ∈ live d v, v z * u (f z)) ≤ energy d v + energy d u ∧
    (2 * (∑ z ∈ live d v, v z * u (f z)) = energy d v + energy d u →
      ∀ z ∈ live d v, u (f z) = v z) := by
  unfold energy
  rw [mul_sum,reindex (g := fun z => u z * u z) h, ← sum_add_distrib]
  have he (z : ℕ) (_ : z ∈ live d v) := (sq_le (v z) (u (f z))).1
  refine ⟨sum_le_sum he,fun hh z hz => ?_⟩
  exact ((sq_le _ _).2 ((sum_eq_sum_iff_of_le he).mp hh z hz)).symm

theorem equal_marks (hd : 0 < d) (h : PriceLe d {u} v) (k : PriceLe d {v} u) :
    ∃ f, Carries d v u f ∧ ∀ z ∈ live d v, u (f z) = v z := by
  obtain ⟨f,hf,ha⟩ := large_dot hd h k
  obtain ⟨g,hg,hb⟩ := large_dot hd k h
  have hc := (dot hf).1
  have he := (dot hg).1
  exact ⟨f,hf,(dot hf).2 (by omega)⟩

def same (e x y : ℕ) := if x ≡ y [MOD e] then 1 else 0
def pairs (d e : ℕ) (v : Vector) := ∑ x ∈ live d v, ∑ y ∈ live d v, same e x y

theorem pair_test (h : Carries d v u f) {e : ℕ} (he : e ∣ d) :
    pairs d e v ≤ pairs d e u ∧
    (pairs d e v = pairs d e u → ∀ x ∈ live d v, ∀ z ∈ live d v, f x ≡ f z [MOD e] → x ≡ z [MOD e]) := by
  have hv : pairs d e u = ∑ x ∈ live d v, ∑ y ∈ live d v, same e (f x) (f y) := by
    rw [pairs,reindex h]
    exact sum_congr rfl fun _ _ => reindex h
  rw [hv,pairs]
  have hl (x : ℕ) (hx : x ∈ live d v) (y : ℕ) (hy : y ∈ live d v) :
      same e x y ≤ same e (f x) (f y) := by
    unfold same
    by_cases hxy : x ≡ y [MOD e]
    · rw [ite_eq_left hxy,ite_eq_left (h.2 x hx y hy e he hxy)]
    · rw [ite_eq_right hxy]
      exact Nat.zero_le _
  have hs (x : ℕ) (hx : x ∈ live d v) := sum_le_sum (hl x hx)
  refine ⟨sum_le_sum hs,fun hh x hx z hz heq => ?_⟩
  have ht := (sum_eq_sum_iff_of_le (hl x hx)).mp ((sum_eq_sum_iff_of_le hs).mp hh x hx) z hz
  simpa [same,heq] using ht

theorem suffices_one (hf : Carries d v u f) (hw : ∀ x ∈ live d v, u (f x) = v x) :
    PriceLe d {u} v := by
  obtain ⟨φ,hφ⟩ := ink hf
  intro m T hT
  refine ⟨u,rfl,φ,sum_le_sum fun i hi => ?_⟩
  rw [on_live,on_live,reindex hf]
  refine sum_le_sum fun x hx => ?_
  rw [hw _ hx]
  by_cases hm : Miss (T i) φ (f x)
  · rw [ite_eq_left hm,ite_eq_left (hφ _ (hT i (mem_range.mp hi)) x hx hm)]
  · rw [ite_eq_right hm]
    exact Nat.zero_le _

theorem rigidity (hd : 0 < d) :
    PriceLe d {u} v ∧ PriceLe d {v} u ↔ Equivalent d v u := by
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨f,hf,hw⟩ := equal_marks hd h k
    obtain ⟨g,hg,_⟩ := equal_marks hd k h
    refine ⟨f,hf,hw,fun x hx z hz e he => ?_⟩
    exact (pair_test hf he).2 (le_antisymm (pair_test hf he).1 (pair_test hg he).1) x hx z hz
  · rintro ⟨f,hf,hw,hr⟩
    let g := Function.invFunOn f (↑(live d v))
    have hg : Set.BijOn g (↑(live d u)) (↑(live d v)) := hf.1.symm hf.1.invOn_invFunOn.symm
    have hh (x : ℕ) (hx : x ∈ live d u) : f (g x) = x := hf.1.invOn_invFunOn.2 hx
    refine ⟨suffices_one hf hw, suffices_one (f := g) ⟨hg,?_⟩ ?_⟩
    · intro x hx z hz e he heq
      apply hr _ (hg.1 hx) _ (hg.1 hz) e he
      rwa [hh _ hx,hh _ hz]
    · intro x hx
      exact (hw _ (hg.1 hx)).symm.trans (congrArg u (hh x hx))

end Relabel
end
end Frontier
