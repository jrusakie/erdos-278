import Frontier.Frequency.Family
import Frontier.Rays.Integer

/-! No synthetic law needs to be realized on the original rows. For
each candidate the right child still has actual labels. Every such
choice works if the candidate is kept. -/
namespace Frontier.Frequency
open Finset Menu Rays Tariff Separation
open scoped Classical
noncomputable section
variable {d e f p q D : ℕ} {u v z : Vector} {L R S : Finset Vector}
variable {I : Type*} {n a b : I → ℕ} {s t : Finset I}
open Relax
variable [DecidableEq I]

theorem actual (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n (s ∪ t))
    (hl : (↑L : Set Vector) ⊆ universeOf n s (Frontier.transfer n s t d))
    {A : Data (Frontier.transfer n s t d) L} (ha : Valid A)
    (hu : u ∈ family A) (b : I → ℕ) :
    PriceLe d (scale A.1 '' repairs n s t d (↑L) b)
      (combine (spanOf n s) (spanOf n t) d u (profile n t (Frontier.transfer n t s d) b)) := by
  have hm : ∀ x ∈ scale A.1 '' (↑L : Set Vector), Trim (Frontier.transfer n s t d) x := by
    rintro _ ⟨x,hx,rfl⟩ i hi
    obtain ⟨a,rfl⟩ := hl hx
    rw [scale,real_trim hn (show Frontier.transfer n s t d ∣ spanOf n s from Nat.gcd_dvd_left _ _) a i hi,
      Nat.mul_zero]
  apply (repair_trim hn hd hm (trim hu) (ha.2.2 _ hu) b).trans
  rintro _ ⟨_,⟨y,hy,rfl⟩,b',hb',rfl⟩
  rw [scale_joint]
  exact PriceLe.refl ⟨_,⟨y,hy,b',hb',rfl⟩,rfl⟩

theorem return_pair (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : d ∣ spanOf n (s ∪ t))
    (hl : Basis (Frontier.transfer n s t d) (universeOf n s (Frontier.transfer n s t d)) L)
    (hr : Basis (Frontier.transfer n t s d) (universeOf n t (Frontier.transfer n t s d)) R)
    {A : Data (Frontier.transfer n s t d) L} (ha : Valid A)
    (hs : Basis d (↑(trials (spanOf n s) (spanOf n t) d A R)) S)
    (hz : z ∈ S) (hu : u ∈ family A)
    (he : z = combine (spanOf n s) (spanOf n t) d u (profile n t (Frontier.transfer n t s d) b)) :
    ∃ w ∈ repairs n s t d (↑L) b, Equivalent d z (scale A.1 w) := by
  have h := actual hn hd hl.1 ha hu b
  rw [← he] at h
  exact seek (Nat.pos_of_dvd_of_pos hd (span_pos hn _))
    (fun _ hx => (Frequency.covers hn hst hd hl hr ha _ hx).trans hs.2.1)
    (hs.2.2 z hz) (genuine hn hst hd hl.1 b) h

theorem divisible (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : d ∣ spanOf n (s ∪ t))
    (hl : Basis (Frontier.transfer n s t d) (universeOf n s (Frontier.transfer n s t d)) L)
    (hr : Basis (Frontier.transfer n t s d) (universeOf n t (Frontier.transfer n t s d)) R)
    {A : Data (Frontier.transfer n s t d) L} (ha : Valid A)
    (hs : Basis d (↑(trials (spanOf n s) (spanOf n t) d A R)) S) (hz : z ∈ S) :
    ∃ a : I → ℕ, scale A.1 (profile n (s ∪ t) d a) = z := by
  have he := Nat.pos_of_dvd_of_pos hd (span_pos hn _)
  obtain ⟨u,hu,v,hv,hz'⟩ := mem.mp (hs.1 hz)
  obtain ⟨b,rfl⟩ := hr.1 hv
  obtain ⟨w,hw,h⟩ := return_pair hn hst hd hl hr ha hs hz hu hz'
  obtain ⟨a,rfl⟩ := genuine hn hst hd hl.1 b hw
  obtain ⟨f,hf,hg⟩ := (Orbit.motion_iff he).mp h
  obtain ⟨c,hc⟩ := Orbit.lift hn hd hf a
  refine ⟨c,funext fun i => ?_⟩
  by_cases hi : i < d
  · rw [scale,hc i hi]
    exact hg i hi
  rw [scale,real_trim hn hd c i hi,Nat.mul_zero,hz']
  exact (project_out he hi _).symm

end
end Frontier.Frequency
