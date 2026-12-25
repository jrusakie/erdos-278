import Frontier.Rays.Raw

/-! Any ray can be replaced, at its own scale, by a genuine repair
of a specified right witness. An indispensable ray has an equivalent
repair at exactly that scale. -/
namespace Frontier.Rays
open Finset
open scoped Classical
noncomputable section
open Separation Menu
variable {d e p q D : ℕ} {u v z : Vector} {U W : Set Vector} {L R : Finset Vector}
open Relax
variable {S : Finset Vector} {I : Type*} {n : I → ℕ} {s t : Finset I}

theorem repair_scaled (hn : ∀ i, 0 < n i)
    (hU : (↑L : Set Vector) ⊆ universeOf n s (Frontier.transfer n s t d))
    (hu : u ∈ grid (Frontier.transfer n s t d) L)
    [DecidableEq I] (hd : d ∣ spanOf n (s ∪ t)) (b : I → ℕ) :
    PriceLe d (scale (multiplier (spanOf n s) (spanOf n t) d L) '' repairs n s t d (↑L) b)
      (combine (spanOf n s) (spanOf n t) d u (profile n t (Frontier.transfer n t s d) b)) := by
  have he : 0 < Frontier.transfer n s t d := Nat.gcd_pos_of_pos_left _ (span_pos hn s)
  obtain ⟨hu',hp⟩ := point he hu
  have hm : ∀ x ∈ scale (denom (Frontier.transfer n s t d) L) '' (↑L : Set Vector),
      Trim (Frontier.transfer n s t d) x := by
    rintro _ ⟨x,hx,rfl⟩ i hi
    obtain ⟨a,rfl⟩ := hU hx
    rw [scale,real_trim hn (show Frontier.transfer n s t d ∣ spanOf n s from Nat.gcd_dvd_left _ _) a i hi,Nat.mul_zero]
  apply (repair_trim hn hd hm hu' hp b).trans
  rintro _ ⟨_,⟨y,hy,rfl⟩,b',hb',rfl⟩
  rw [scale_joint]
  exact PriceLe.refl ⟨_,⟨y,hy,b',hb',rfl⟩,rfl⟩

theorem seek (he : 0 < d) (hu : Generates d U (scale D '' universeOf n s d))
    (hz : Needed d U z) (hw : W ⊆ universeOf n s d) (hp : PriceLe d (scale D '' W) z) :
    ∃ w ∈ W, Equivalent d z (scale D w) := by
  have ha : ∀ v ∈ scale D '' W, mass d v ≤ max (mass d z) (D * spanOf n s) := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨a,rfl⟩ := hw hv
    have hh := Nat.mul_le_mul_left D (profile_mass n s he a)
    simp only [mass,mul_sum,scale] at hh ⊢
    exact hh.trans (le_max_right _ _)
  have hg : Generates d U (scale D '' W) := fun _ h => hu _ (Set.image_mono hw h)
  obtain ⟨_,⟨w,hw',rfl⟩,hh⟩ := must he (le_max_left _ _) ha hz hp hg
  exact ⟨w,hw',hh⟩

variable [DecidableEq I]
theorem find_pair (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : d ∣ spanOf n (s ∪ t))
    (hl : Basis (Frontier.transfer n s t d) (universeOf n s (Frontier.transfer n s t d)) L)
    (hr : Basis (Frontier.transfer n t s d) (universeOf n t (Frontier.transfer n t s d)) R)
    (hs : Basis d (↑(raw (spanOf n s) (spanOf n t) d L R)) S)
    (hz : z ∈ S) (hu : u ∈ grid (Frontier.transfer n s t d) L)
    (hz' : z = combine (spanOf n s) (spanOf n t) d u v) :
    ∀ b : I → ℕ, profile n t (Frontier.transfer n t s d) b = v →
      ∃ w ∈ repairs n s t d (↑L) b, Equivalent d z (scale (multiplier (spanOf n s) (spanOf n t) d L) w) := by
  intro b hb
  rw [← hb] at hz'
  have h := repair_scaled hn hl.1 hu hd b
  rw [← hz'] at h
  exact seek (Nat.pos_of_dvd_of_pos hd (span_pos hn _))
    (fun _ hx => (adequate hn hst hd hl hr _ hx).trans hs.2.1)
    (hs.2.2 z hz) (genuine hn hst hd hl.1 b) h

theorem find (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : d ∣ spanOf n (s ∪ t))
    (hl : Basis (Frontier.transfer n s t d) (universeOf n s (Frontier.transfer n s t d)) L)
    (hr : Basis (Frontier.transfer n t s d) (universeOf n t (Frontier.transfer n t s d)) R)
    (hs : Basis d (↑(raw (spanOf n s) (spanOf n t) d L R)) S)
    (hz : z ∈ S) :
    ∃ v ∈ R, ∀ b : I → ℕ, profile n t (Frontier.transfer n t s d) b = v →
      ∃ w ∈ repairs n s t d (↑L) b, Equivalent d z (scale (multiplier (spanOf n s) (spanOf n t) d L) w) := by
  obtain ⟨u,hu,v,hv,hz'⟩ := mem_raw.mp (hs.1 hz)
  exact ⟨v,hv,find_pair hn hst hd hl hr hs hz hu hz'⟩

end
end Frontier.Rays
