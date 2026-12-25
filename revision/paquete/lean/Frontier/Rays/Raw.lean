import Frontier.Rays.Grid
import Frontier.Relax.Basis

/-! A parent calculation using only the two input menus. Before
removing redundant records, all values have a common denominator. -/
namespace Frontier.Rays
open Finset
open scoped Classical
noncomputable section
open Separation Menu
variable {d e p q D : ℕ} {u v z : Vector} {U W : Set Vector} {L R : Finset Vector}
open Relax
variable {S : Finset Vector} {I : Type*} {n : I → ℕ} {s t : Finset I}

def raw (p q d : ℕ) (L R : Finset Vector) : Finset Vector :=
  ((grid (p.gcd (q.lcm d)) L) ×ˢ R).image (fun x => combine p q d x.1 x.2)
def multiplier (p q d : ℕ) (L : Finset Vector) := denom (p.gcd (q.lcm d)) L

theorem finite (p q d : ℕ) (L R : Finset Vector) :
    (raw p q d L R).card ≤ budget (p.gcd (q.lcm d)) L.card * R.card := by
  apply card_image_le.trans
  rw [card_product]
  exact Nat.mul_le_mul_right _ (card_image_le.trans (number _ _))

theorem mem_raw : z ∈ raw p q d L R ↔
    ∃ u ∈ grid (p.gcd (q.lcm d)) L, ∃ v ∈ R, z = combine p q d u v := by
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,hm,rfl⟩ := mem_image.mp h
    exact ⟨u,(mem_product.mp hm).1,v,(mem_product.mp hm).2,rfl⟩
  rintro ⟨u,hu,v,hv,rfl⟩
  exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,rfl⟩

theorem compress (hp : 0 < p) (hL : (↑L : Set Vector) ⊆ ↑(box p (p.gcd (q.lcm d))))
    (hz : z ∈ Relax.merge p q d L R) :
    PriceLe d (↑(raw p q d L R)) (scale (multiplier p q d L) z) := by
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_merge.mp hz
  have he := Nat.gcd_pos_of_pos_left (q.lcm d) hp
  obtain ⟨hb,hk⟩ := (rule he hL).mp hu
  intro m T _
  obtain ⟨x,hx,h⟩ := substituting he (mem_box.mp hb).1 hk
    (before p q d v (total d Prod.snd m T))
  refine ⟨_,mem_raw.mpr ⟨x,hx,v,hv,rfl⟩,Prod.snd,?_⟩
  rw [scale_price]
  exact h

theorem trim_raw (hd : 0 < d) (hz : z ∈ raw p q d L R) : Trim d z := by
  obtain ⟨_,_,_,_,rfl⟩ := mem_raw.mp hz
  exact fun _ hx => project_out hd hx _

variable [DecidableEq I]

theorem adequate (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : d ∣ spanOf n (s ∪ t))
    (hl : Basis (Frontier.transfer n s t d) (universeOf n s (Frontier.transfer n s t d)) L)
    (hr : Basis (Frontier.transfer n t s d) (universeOf n t (Frontier.transfer n t s d)) R) :
    Generates d (↑(raw (spanOf n s) (spanOf n t) d L R))
      (scale (multiplier (spanOf n s) (spanOf n t) d L) '' universeOf n (s ∪ t) d) := by
  rintro _ ⟨_,⟨a,rfl⟩,rfl⟩ m T hT
  obtain ⟨b,hb,c,φ,_,he⟩ := shift_left hn hst.symm
    (show d ∣ spanOf n (t ∪ s) by rwa [union_comm]) a a Prod.snd m T hT (concrete hr)
  rw [← reverse_stitch hst c b,Relax.splice hn hst hd,union_comm t s,Cut.stitch_self] at he
  have ht : Frontier.transfer n s t d ∣ spanOf n s := Nat.gcd_dvd_left _ _
  have hx := real_trim hn ht c
  obtain ⟨y,hy,hh⟩ := substituting (Nat.pos_of_dvd_of_pos ht (span_pos hn _)) hx
    (hl.2.1 _ ⟨c,rfl⟩) (before (spanOf n s) (spanOf n t) d
      (profile n t (Frontier.transfer n t s d) b) (total d φ m T))
  refine ⟨_,mem_raw.mpr ⟨y,hy,_,hb,rfl⟩,φ,?_⟩
  rw [scale_price]
  exact hh.trans (Nat.mul_le_mul_left _ he)

end
end Frontier.Rays
