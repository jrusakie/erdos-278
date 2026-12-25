import Frontier.Frequency.Repair

/-! Any valid choice of numerical laws and any irredundant reduction
deliver a minimum menu for the original problem. -/
namespace Frontier.Frequency
open Finset Menu Rays Tariff Separation
open scoped Classical
noncomputable section
variable {d e f p q D : ℕ} {u v z : Vector} {L R S : Finset Vector}
variable {I : Type*} {n a b : I → ℕ} {s t : Finset I}
def unscale (D : ℕ) (S : Finset Vector) := S.image (divide D)

theorem count (D : ℕ) {A : Data (p.gcd (q.lcm d)) L}
    (hs : Basis d (↑(trials p q d A R)) S) :
    (unscale D S).card ≤ L.card * (paints (p.gcd (q.lcm d))).card * R.card :=
  card_image_le.trans ((card_le_card (show S ⊆ trials p q d A R from fun _ hx => hs.1 hx)).trans
    (bound p q d A R))

variable [DecidableEq I]

theorem integrity (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : d ∣ spanOf n (s ∪ t))
    (hl : Basis (Frontier.transfer n s t d) (universeOf n s (Frontier.transfer n s t d)) L)
    (hr : Basis (Frontier.transfer n t s d) (universeOf n t (Frontier.transfer n t s d)) R)
    {A : Data (Frontier.transfer n s t d) L} (ha : Valid A)
    (hs : Basis d (↑(trials (spanOf n s) (spanOf n t) d A R)) S) :
    (↑S : Set Vector) = scale A.1 '' (↑(unscale A.1 S) : Set Vector) ∧
    (↑(unscale A.1 S) : Set Vector) ⊆ universeOf n (s ∪ t) d := by
  constructor
  · ext z
    constructor
    · intro hz
      obtain ⟨a,rfl⟩ := divisible hn hst hd hl hr ha hs hz
      refine ⟨_,mem_image_of_mem _ hz,?_⟩
      rw [cancel ha.1]
    rintro ⟨x,hx,rfl⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨a,rfl⟩ := divisible hn hst hd hl hr ha hs hy
    rwa [cancel ha.1]
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  obtain ⟨a,rfl⟩ := divisible hn hst hd hl hr ha hs hy
  rw [cancel ha.1]
  exact ⟨a,rfl⟩

theorem join (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : d ∣ spanOf n (s ∪ t))
    (hl : Basis (Frontier.transfer n s t d) (universeOf n s (Frontier.transfer n s t d)) L)
    (hr : Basis (Frontier.transfer n t s d) (universeOf n t (Frontier.transfer n t s d)) R)
    {A : Data (Frontier.transfer n s t d) L} (ha : Valid A)
    (hs : Basis d (↑(trials (spanOf n s) (spanOf n t) d A R)) S) :
    Basis d (universeOf n (s ∪ t) d) (unscale A.1 S) := by
  obtain ⟨he,hg⟩ := integrity hn hst hd hl hr ha hs
  refine ⟨hg,?_,reduced ha.1 (by rw [← he]; exact hs.2.2)⟩
  intro u hu
  apply shrink ha.1
  rw [← he]
  exact (covers hn hst hd hl hr ha _ (Set.mem_image_of_mem _ hu)).trans hs.2.1

theorem recovery (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : d ∣ spanOf n (s ∪ t))
    (hl : Basis (Frontier.transfer n s t d) (universeOf n s (Frontier.transfer n s t d)) L)
    (hr : Basis (Frontier.transfer n t s d) (universeOf n t (Frontier.transfer n t s d)) R)
    {A : Data (Frontier.transfer n s t d) L} (ha : Valid A)
    (hs : Basis d (↑(trials (spanOf n s) (spanOf n t) d A R)) S) (hz : z ∈ unscale A.1 S) :
    ∃ v ∈ R, ∀ b : I → ℕ, profile n t (Frontier.transfer n t s d) b = v →
      ∃ x ∈ L, ∃ b', Moved n t ((spanOf n t).lcm d) (Frontier.transfer n s t d) b b' ∧
        ∃ g, Orbit.Motion d g ∧ ∀ j < d,
          combine (spanOf n s) (spanOf n t) d x (profile n t (Frontier.transfer n t s d) b') (g j) = z j := by
  have hx : scale A.1 z ∈ (↑S : Set Vector) := by
    rw [(integrity hn hst hd hl hr ha hs).1]
    exact ⟨z,hz,rfl⟩
  obtain ⟨u,hu,v,hv,hz'⟩ := mem.mp (hs.1 hx)
  refine ⟨v,hv,?_⟩
  rintro b rfl
  obtain ⟨_,⟨x,hx',b',hm,rfl⟩,hw⟩ := return_pair hn hst hd hl hr ha hs hx hu hz'
  obtain ⟨g,hg,hg'⟩ := (Orbit.motion_iff (Nat.pos_of_dvd_of_pos hd (span_pos hn _))).mp hw
  exact ⟨x,hx',b',hm,g,hg,fun j hj => Nat.eq_of_mul_eq_mul_left ha.1 (hg' j hj)⟩

end
end Frontier.Frequency
