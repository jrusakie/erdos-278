import Frontier.Finite

/-! A smaller criterion when no retained candidate has fewer live
coordinates. Zero-price tests force the same map on all the congruence
partitions. -/
namespace Frontier
open Finset
open scoped Classical
noncomputable section

def live (d : ℕ) (u : Vector) := (range d).filter fun z => u z ≠ 0

def Carries (d : ℕ) (v u : Vector) (f : ℕ → ℕ) :=
  Set.BijOn f (↑(live d v)) (↑(live d u)) ∧
  ∀ x ∈ live d v, ∀ z ∈ live d v, ∀ e, e ∣ d → x ≡ z [MOD e] → f x ≡ f z [MOD e]

namespace Relabel
variable {d : ℕ} {u v : Vector} {U : Set Vector} {φ : Ink} {f : ℕ → ℕ}

theorem lt {x : ℕ} (h : x ∈ live d v) : x < d := mem_range.mp (mem_filter.mp h).1

theorem on_live (d : ℕ) (v : Vector) (φ : Ink) (T : Test) :
    response d v φ T = ∑ z ∈ live d v, if Miss T φ z then v z else 0 := by
  rw [live, sum_filter, response]
  apply sum_congr rfl
  intro z _
  by_cases hv : v z = 0 <;> simp [hv]

def field (d : ℕ) (v : Vector) :=
  (catalogue d).filter fun T => response d v Prod.snd T = 0

def Accepts (d : ℕ) (v u : Vector) (φ : Ink) :=
  ∀ T ∈ field d v, response d u φ T = 0

theorem force {J : Type*} (hd : 0 < d) (h : PriceLe d U v)
    (s : Finset J) (T : J → Test) (hT : ∀ i ∈ s, Legal d (T i)) :
    ∃ u ∈ U, ∃ φ : Ink, Accepts d v u φ ∧ (∑ i ∈ s, response d u φ (T i)) ≤
      ∑ i ∈ s, response d v Prod.snd (T i) := by
  let B := ∑ i ∈ s, response d v Prod.snd (T i)
  let a := (field d v) ×ˢ (range (B+1))
  let t := Sum.elim (fun p : Test × ℕ => p.1) T
  have he (u : Vector) (φ : Ink) :
      ∑ z ∈ a.disjSum s, response d u φ (t z) =
        (∑ A ∈ field d v, (B+1) * response d u φ A) +
        ∑ i ∈ s, response d u φ (T i) := by
    rw [sum_disjSum, sum_product]
    simp [t]
  obtain ⟨u,hu,φ,hφ⟩ := h.family (a.disjSum s) t (by
    intro z hz
    rcases mem_disjSum.mp hz with ⟨p,hp,rfl⟩ | ⟨i,hi,rfl⟩
    · exact (mem_catalogue hd).mp (mem_filter.mp (mem_product.mp hp).1).1
    · exact hT i hi)
  have hz : (∑ A ∈ field d v, (B+1) * response d v Prod.snd A) = 0 :=
    sum_eq_zero fun _ hA => by rw [(mem_filter.mp hA).2,Nat.mul_zero]
  rw [he,he,hz,zero_add] at hφ
  refine ⟨u,hu,φ,?_,(Nat.le_add_left _ _).trans hφ⟩
  intro A hA
  have hm : (B+1) * response d u φ A ≤ B :=
    (single_le_sum (f := fun a => (B+1) * response d u φ a) (fun _ _ => Nat.zero_le _) hA).trans
      ((Nat.le_add_right _ _).trans hφ)
  by_contra ht
  have := Nat.le_mul_of_pos_right (B+1) (Nat.pos_of_ne_zero ht)
  omega

def push (d : ℕ) (φ : Ink) (z : ℕ) := φ (d,z) % d

def good (d : ℕ) (v : Vector) (φ : Ink) :=
  (live d v).filter fun z => ∀ e, e ∣ d → push d φ z ≡ φ (e,z%e) [MOD e]

theorem covers (hd : 0 < d) (h : Accepts d v u φ) :
    live d u ⊆ (good d v φ).image (push d φ) := by
  intro y hy
  let T := (alphabet d).filter fun j => ¬ y ≡ φ j [MOD j.1]
  have hm : Miss T φ y := fun _ hj => (mem_filter.mp hj).2
  have ha : response d v Prod.snd T ≠ 0 := by
    intro hz
    have hr := h T (mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),hz⟩)
    rw [on_live] at hr
    exact (mem_filter.mp hy).2 (by simpa only [ite_eq_left hm] using (sum_eq_zero_iff.mp hr y hy))
  rw [on_live] at ha
  have hh : ∃ z ∈ live d v, Miss T Prod.snd z := by
    by_contra! hh
    exact ha (sum_eq_zero fun z hz => ite_eq_right (hh z hz))
  obtain ⟨z,hz,hz'⟩ := hh
  have he (e : ℕ) (he : e ∣ d) : y ≡ φ (e,z%e) [MOD e] := by
    by_contra heq
    have hv := Nat.mod_lt z (Nat.pos_of_dvd_of_pos he hd)
    have hle := Nat.le_of_dvd hd he
    have hmem : (e,z%e) ∈ alphabet d := mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_range_succ_iff.mpr hle, mem_range.mpr (hv.trans_le hle)⟩,he,hv⟩
    exact hz' (e,z%e) (mem_filter.mpr ⟨hmem,heq⟩) (Nat.mod_modEq z e).symm
  have heq : push d φ z = y := by
    have h₀ := he d (dvd_refl _)
    rw [Nat.mod_eq_of_lt (lt hz),Nat.ModEq,Nat.mod_eq_of_lt (lt hy)] at h₀
    exact h₀.symm
  exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,by rw [heq]; exact he⟩,heq⟩

theorem smaller (hd : 0 < d) (h : Accepts d v u φ) :
    (live d u).card ≤ (live d v).card :=
  (card_le_card (covers hd h)).trans (card_image_le.trans (card_filter_le _ _))

theorem bijection (hd : 0 < d) (h : Accepts d v u φ)
    (hle : (live d v).card ≤ (live d u).card) : Carries d v u (push d φ) := by
  have hcov := covers hd h
  have hg : good d v φ = live d v :=
    eq_of_subset_of_card_le (filter_subset _ _)
      (hle.trans ((card_le_card hcov).trans card_image_le))
  rw [hg] at hcov
  have hi : live d u = (live d v).image (push d φ) :=
    eq_of_subset_of_card_le hcov (card_image_le.trans hle)
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro z hz
    change push d φ z ∈ live d u
    rw [hi]
    exact mem_image_of_mem _ hz
  · exact card_image_iff.mp (Nat.le_antisymm card_image_le ((hi ▸ hle : (live d v).card ≤ _)))
  · intro y hy
    exact mem_image.mp (hcov hy)
  · intro x hx z hz e he hxe
    have hk (i : ℕ) (hi : i ∈ live d v) := (mem_filter.mp
      (show i ∈ good d v φ from hg.symm ▸ hi)).2 e he
    have e₁ := hk x hx
    rw [show x % e = z % e from hxe] at e₁
    exact e₁.trans (hk z hz).symm

end Relabel
end
end Frontier
