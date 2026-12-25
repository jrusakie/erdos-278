import Frontier.Orbit.Action

/-! When all alternatives have positive entries, it is enough to
compare ordinary weighted sums up to motion. -/
namespace Frontier.Orbit
open Finset Relabel Menu
open scoped Classical
noncomputable section
variable {d : ℕ} {u v : Vector} {U : Set Vector} {f : ℕ → ℕ}

def bill (d : ℕ) (w v : Vector) := ∑ x ∈ range d, w x * v x

def Tests (d : ℕ) (U : Set Vector) (v : Vector) :=
  ∀ w : Vector, ∃ u ∈ U, ∃ f, Motion d f ∧ bill d w (u ∘ f) ≤ bill d w v

theorem sufficient (hd₀ : 0 < d) (h : Tests d U v) : PriceLe d U v := by
  intro m T hT
  obtain ⟨u,hu,f,hf,hh⟩ := h (load m T)
  refine ⟨u,hu,fun j => f j.2,?_⟩
  unfold bill at hh
  rw [pay,pay] at hh
  refine le_trans ?_ hh
  refine sum_le_sum fun i hi => ?_
  unfold response
  have he (g : Vector) : (∑ z ∈ range d, g z) = ∑ x ∈ range d, g (f x) := by
    symm
    exact sum_bij (fun i _ => f i) (fun _ hx => hf.perm.mapsTo hx)
      (fun _ hx _ hy h => hf.perm.injOn hx hy h)
      (fun _ hy => by obtain ⟨x,hx,h⟩ := hf.perm.surjOn hy; exact ⟨x,hx,h⟩) (fun _ _ => rfl)
  rw [he]
  refine sum_le_sum fun x hx => ?_
  by_cases hm : Miss (T i) (fun j => f j.2) (f x)
  · have hb : Miss (T i) Prod.snd x := by
      intro j hj hg
      obtain ⟨hd,hj'⟩ := hT i (mem_range.mp hi) j hj
      have hl := hj'.trans_le (Nat.le_of_dvd hd₀ hd)
      exact hm j hj ((hf.keep _ (mem_range.mp hx) _ hl _ hd).mp hg)
    rw [ite_eq_left hm,ite_eq_left hb]
    exact le_rfl
  rw [ite_eq_right hm]
  exact Nat.zero_le _

theorem full_case (hd : 0 < d) (hu : ∀ u ∈ U, 0 < volume d u) (h : PriceLe d U v) : Tests d U v := by
  intro w
  have hl (u) (hm : u ∈ U) : (live d v).card ≤ (live d u).card := by
    rw [full (hu u hm)]
    exact card_le_card (filter_subset _ _)
  obtain ⟨u,hm,f,hf,he⟩ := extract hd h hl w
  have hcard : (live d v).card = (live d u).card := by
    simpa using (reindex (g := fun _ => 1) hf).symm
  have hh : live d v = range d := eq_of_subset_of_card_le (filter_subset _ _)
    (by rw [hcard,full (hu u hm)])
  have hrev (e) (he : e ∣ d) := (pair_test hf he).2 (by rw [pairs,pairs,hh,full (hu u hm)])
  unfold Carries at hf
  rw [hh,full (hu u hm)] at hf
  rw [hh] at hrev he
  refine ⟨u,hm,f,⟨hf.1,?_⟩,he⟩
  exact fun x hx y hy e he =>
    ⟨hf.2 _ (mem_range.mpr hx) _ (mem_range.mpr hy) e he,
      hrev e he _ (mem_range.mpr hx) _ (mem_range.mpr hy)⟩

end
end Frontier.Orbit
