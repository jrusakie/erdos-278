import Frontier.Orbit.Weights

/-! A prime separator allows arbitrary profiles, including zeros.
Nested tests give a partial matching by least-priced preimages. -/
namespace Frontier.Orbit
open Finset Relabel Menu
open scoped Classical
noncomputable section
variable {d m : ℕ} {u v w : Vector} {U : Set Vector} {f : ℕ → ℕ}

theorem prime_motion (hd : d.Prime) (φ : Ink) (w : Vector) :
    ∃ f, Motion d f ∧ ∀ x < d, ∀ z < d, f x = push d φ z → w x ≤ w z := by
  let s := (range d).image (push d φ)
  have he (y) : ∃ j, y ∈ s → j < d ∧ push d φ j = y ∧
      ∀ z < d, push d φ z = y → w j ≤ w z := by
    by_cases hy : y ∈ s
    · obtain ⟨i,hi,hh⟩ := mem_image.mp hy
      obtain ⟨x,hx,hb⟩ := exists_min_image ((range d).filter fun z => push d φ z = y) w
        ⟨i,mem_filter.mpr ⟨hi,hh⟩⟩
      obtain ⟨ha,hc⟩ := mem_filter.mp hx
      exact ⟨x,fun _ => ⟨mem_range.mp ha,hc,fun z hz h => hb z (mem_filter.mpr ⟨mem_range.mpr hz,h⟩)⟩⟩
    exact ⟨0,fun h => (hy h).elim⟩
  choose g hg using he
  have hl (x) (hx : x ∈ s) : x < d :=
    (hg x hx).2.1 ▸ (Nat.mod_lt (φ (d,g x)) hd.pos)
  have hs : Same (fun _ => d) s g id := by
    intro x hx y hy e he _
    rcases (Nat.dvd_prime hd).mp he with rfl|rfl
    · exact iff_of_true Nat.modEq_one Nat.modEq_one
    constructor
    · intro h
      have hh := h.eq_of_lt_of_lt (hg _ hx).1 (hg _ hy).1
      have hm := (hg _ hx).2.1
      rw [hh,(hg _ hy).2.1] at hm
      rw [hm]
    · intro h
      rw [show x = y from h.eq_of_lt_of_lt (hl _ hx) (hl _ hy)]
  obtain ⟨f,hf,ha⟩ := extend hd.pos (fun _ _ => dvd_refl _) hs
  refine ⟨f,hf,?_⟩
  intro x hx z hz hh
  have hs' : f x ∈ s := mem_image.mpr ⟨z,mem_range.mpr hz,hh.symm⟩
  have ht := hg _ hs'
  have hy : f (g (f x)) = f x :=
    ((ha _ hs' _ ht.1).mp (Nat.ModEq.refl _)).eq_of_lt_of_lt (hf.lt ht.1) (hf.lt hx)
  have heq := hf.perm.injOn (mem_range.mpr ht.1) (mem_range.mpr hx) hy
  exact heq ▸ ht.2.2 z hz hh.symm

def threshold (d : ℕ) (w : Vector) (t : ℕ) :=
  ((range d).filter fun x => w x ≤ t).image fun x => (d,x)

theorem legal_threshold (d : ℕ) (w : Vector) (t : ℕ) : Legal d (threshold d w t) := by
  intro j hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
  exact ⟨dvd_refl _,mem_range.mp (mem_filter.mp hx).1⟩

theorem levels (hv : ∀ i < d, w i ≤ m) (u : Vector) :
    bill d w u = ∑ t ∈ range m, ∑ x ∈ range d, if t < w x then u x else 0 := by
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  have he : (range m).filter (· < w x) = range (w x) := by
    ext y
    rw [mem_filter,mem_range,mem_range]
    exact and_iff_right_of_imp fun h => h.trans_le (hv x (mem_range.mp hx))
  rw [← sum_filter,he,sum_const,card_range,smul_eq_mul]

theorem original (hv : ∀ i < d, w i ≤ m) (v : Vector) :
    invoice d v Prod.snd m (threshold d w) = bill d w v := by
  rw [levels hv]
  refine sum_congr rfl fun t _ => sum_congr rfl fun x hx => ?_
  apply if_congr _ rfl rfl
  constructor
  · intro hm
    by_contra! h
    exact hm (d,x) (mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩,rfl⟩) (Nat.ModEq.refl _)
  intro h j hj he
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
  obtain ⟨hz,hw⟩ := mem_filter.mp hz
  have heq := he.eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hz)
  exact h.not_ge (heq.symm ▸ hw)

theorem prime_case (hd : d.Prime) (h : PriceLe d U v) : Tests d U v := by
  intro w
  let m := (range d).sup w
  have hv : ∀ i < d, w i ≤ m := fun i hi => le_sup (f := w) (mem_range.mpr hi)
  obtain ⟨u,hu,φ,hc⟩ := h m (threshold d w) (fun t _ => legal_threshold d w t)
  obtain ⟨f,hf,hh⟩ := prime_motion hd φ w
  refine ⟨u,hu,f,hf,?_⟩
  rw [original hv] at hc
  rw [levels hv (u ∘ f)]
  refine le_trans ?_ hc
  apply sum_le_sum
  intro t _
  let g (y) := if Miss (threshold d w t) φ y then u y else 0
  have he : (∑ x ∈ range d, g (f x)) = ∑ y ∈ range d, g y :=
    sum_bij (fun i _ => f i) (fun _ hx => hf.perm.mapsTo hx)
      (fun _ hx _ hy h => hf.perm.injOn hx hy h)
      (fun _ hy => by obtain ⟨x,hx,h⟩ := hf.perm.surjOn hy; exact ⟨x,hx,h⟩) (fun _ _ => rfl)
  refine le_trans ?_ he.le
  refine sum_le_sum fun x hx => ?_
  by_cases hb : t < w x
  · have hm : Miss (threshold d w t) φ (f x) := by
      intro j hj ht
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
      obtain ⟨hz,hw⟩ := mem_filter.mp hz
      have hy : f x = push d φ z :=
        (Nat.mod_eq_of_lt (hf.lt (mem_range.mp hx))).symm.trans ht
      exact hb.not_ge ((hh _ (mem_range.mp hx) _ (mem_range.mp hz) hy).trans hw)
    unfold g
    rw [ite_eq_left hb,ite_eq_left hm]
    exact le_rfl
  rw [ite_eq_right hb]
  exact Nat.zero_le _

end
end Frontier.Orbit
