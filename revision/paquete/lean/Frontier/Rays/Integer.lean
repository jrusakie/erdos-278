import Frontier.Rays.Bridge

/-! No rounding. Every retained record is exactly a multiple of the
common denominator in every cell, and every quotient is real. -/
namespace Frontier.Rays
open Finset
open scoped Classical
noncomputable section
open Separation Menu
variable {d e p q D : ℕ} {u v z : Vector} {U W : Set Vector} {L R : Finset Vector}
open Relax
variable {S : Finset Vector} {I : Type*} {n : I → ℕ} {s t : Finset I}

def divide (D : ℕ) (z : Vector) : Vector := fun x => z x / D

def output (p q d : ℕ) (L S : Finset Vector) := S.image (divide (multiplier p q d L))

theorem cancel (hD : 0 < D) (u : Vector) : divide D (scale D u) = u :=
  funext fun _ => Nat.mul_div_cancel_left _ hD

theorem shrink (hD : 0 < D) (hh : PriceLe d (scale D '' U) (scale D u)) :
    PriceLe d U u := by
  intro m T hT
  obtain ⟨_,⟨v,hv,rfl⟩,φ,h⟩ := hh m T hT
  rw [scale_price,scale_price] at h
  exact ⟨v,hv,φ,le_of_mul_le_mul_left h hD⟩

theorem reduced (hD : 0 < D) (h : Reduced d (scale D '' U)) : Reduced d U := by
  intro u hu he
  apply h _ (Set.mem_image_of_mem _ hu)
  apply (enlarge D he).trans
  rintro _ ⟨v,⟨hv,hn⟩,rfl⟩
  exact PriceLe.refl ⟨Set.mem_image_of_mem _ hv,fun h => hn (inject hD h)⟩

variable [DecidableEq I]

theorem exact_scale (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : d ∣ spanOf n (s ∪ t))
    (hl : Basis (Frontier.transfer n s t d) (universeOf n s (Frontier.transfer n s t d)) L)
    (hr : Basis (Frontier.transfer n t s d) (universeOf n t (Frontier.transfer n t s d)) R)
    (hs : Basis d (↑(raw (spanOf n s) (spanOf n t) d L R)) S)
    (hz : z ∈ S) :
    ∃ a : I → ℕ, scale (multiplier (spanOf n s) (spanOf n t) d L) (profile n (s ∪ t) d a) = z := by
  obtain ⟨v,hv,hh⟩ := find hn hst hd hl hr hs hz
  obtain ⟨b,hb⟩ := hr.1 hv
  obtain ⟨w,hw,h⟩ := hh b hb
  obtain ⟨a,rfl⟩ := genuine hn hst hd hl.1 b hw
  have he := Nat.pos_of_dvd_of_pos hd (span_pos hn _)
  obtain ⟨f,hf,hg⟩ := (Orbit.motion_iff he).mp h
  obtain ⟨c,hc⟩ := Orbit.lift hn hd hf a
  refine ⟨c,funext fun i => ?_⟩
  by_cases hi : i < d
  · rw [scale,hc i hi]
    exact hg i hi
  rw [scale,real_trim hn hd c i hi,Nat.mul_zero,trim_raw he (hs.1 hz) i hi]

theorem integral (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : d ∣ spanOf n (s ∪ t))
    (hl : Basis (Frontier.transfer n s t d) (universeOf n s (Frontier.transfer n s t d)) L)
    (hr : Basis (Frontier.transfer n t s d) (universeOf n t (Frontier.transfer n t s d)) R)
    (hs : Basis d (↑(raw (spanOf n s) (spanOf n t) d L R)) S) :
    (↑S : Set Vector) = scale (multiplier (spanOf n s) (spanOf n t) d L) ''
      (↑(output (spanOf n s) (spanOf n t) d L S) : Set Vector) ∧
    (↑(output (spanOf n s) (spanOf n t) d L S) : Set Vector) ⊆ universeOf n (s ∪ t) d := by
  have hD : 0 < multiplier (spanOf n s) (spanOf n t) d L := denom_pos _ _
  constructor
  · ext z
    constructor
    · intro hz
      obtain ⟨a,rfl⟩ := exact_scale hn hst hd hl hr hs hz
      refine ⟨_,mem_image_of_mem _ hz,?_⟩
      rw [cancel hD]
    rintro ⟨x,hx,rfl⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨a,rfl⟩ := exact_scale hn hst hd hl hr hs hy
    rwa [cancel hD]
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  obtain ⟨a,rfl⟩ := exact_scale hn hst hd hl hr hs hy
  rw [cancel hD]
  exact ⟨a,rfl⟩

end
end Frontier.Rays
