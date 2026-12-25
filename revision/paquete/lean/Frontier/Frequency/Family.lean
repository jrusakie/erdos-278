import Frontier.Frequency.Substitute
import Frontier.Relax.Basis

/-! Scale, laws and the candidate list at a numerical join. -/
namespace Frontier.Frequency
open Finset Menu Rays Tariff Separation
open scoped Classical
noncomputable section
variable {d e f p q D : ℕ} {u v z : Vector} {L R S : Finset Vector}
variable {I : Type*} {n a b : I → ℕ} {s t : Finset I}
abbrev Data (e : ℕ) (L : Finset Vector) := ℕ × (↥L → Law e)

def family (A : Data e L) :=
  (univ : Finset (Bid e L)).image (fun i => view (A.2 i.1) i.2.val)

def Valid (A : Data e L) :=
  0 < A.1 ∧ (∀ i, view (A.2 i) Prod.snd = scale A.1 i.val) ∧
    ∀ u ∈ family A, PriceLe e (scale A.1 '' (↑L : Set Vector)) u

theorem member {A : Data e L} (i : ↥L) {φ : Ink} (h : φ ∈ paints e) :
    view (A.2 i) φ ∈ family A :=
  mem_image.mpr ⟨(i,⟨φ,h⟩),mem_univ _,rfl⟩

theorem trim {A : Data e L} (h : u ∈ family A) : Relax.Trim e u := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact trimmed _ _

theorem size (A : Data e L) : (family A).card ≤ L.card * (paints e).card := by
  have h : (family A).card ≤ Fintype.card (Bid e L) := card_image_le.trans (card_univ.le)
  simpa only [Bid,Fintype.card_prod,Fintype.card_coe] using h

def trials (p q d : ℕ) {L : Finset Vector} (A : Data (p.gcd (q.lcm d)) L)
    (R : Finset Vector) :=
  (family A ×ˢ R).image (fun i => combine p q d i.1 i.2)

variable {A : Data (p.gcd (q.lcm d)) L}

theorem mem : z ∈ trials p q d A R ↔
    ∃ u ∈ family A, ∃ v ∈ R, z = combine p q d u v := by
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,hm,rfl⟩ := mem_image.mp h
    exact ⟨u,(mem_product.mp hm).1,v,(mem_product.mp hm).2,rfl⟩
  rintro ⟨u,hu,v,hv,rfl⟩
  exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,rfl⟩

theorem bound (p q d : ℕ) {L : Finset Vector} (A : Data (p.gcd (q.lcm d)) L)
    (R : Finset Vector) :
    (trials p q d A R).card ≤ L.card * (paints (p.gcd (q.lcm d))).card * R.card := by
  apply card_image_le.trans
  rw [card_product]
  exact Nat.mul_le_mul_right _ (size A)

variable [DecidableEq I]

theorem covers (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : d ∣ spanOf n (s ∪ t))
    (hl : Basis (Frontier.transfer n s t d) (universeOf n s (Frontier.transfer n s t d)) L)
    (hr : Basis (Frontier.transfer n t s d) (universeOf n t (Frontier.transfer n t s d)) R)
    {B : Data (Frontier.transfer n s t d) L} (hb : Valid B) :
    Generates d (↑(trials (spanOf n s) (spanOf n t) d B R))
      (scale B.1 '' universeOf n (s ∪ t) d) := by
  rintro _ ⟨_,⟨a,rfl⟩,rfl⟩ k T hT
  obtain ⟨b,hb',c,ψ,_,he⟩ := shift_left hn hst hd a a Prod.snd k T hT (Relax.concrete hl)
  let i : ↥L := ⟨profile n s (Frontier.transfer n s t d) b,hb'⟩
  obtain ⟨r,hr',φ,hφ,ψ',hh⟩ := replace (span_pos hn s) (span_pos hn t)
    (Nat.pos_of_dvd_of_pos hd (span_pos hn _)) (B.2 i)
    (hr.2.1 (profile n t (Frontier.transfer n t s d) c) ⟨c,rfl⟩) ψ k T hT
  rw [Relax.splice hn hst hd,Cut.stitch_self] at he
  erw [hb.2.1 i,scale_joint,scale_price] at hh
  refine ⟨_,mem.mpr ⟨_,member (A:=B) i hφ,r,hr',rfl⟩,ψ',?_⟩
  rw [scale_price]
  exact hh.trans (Nat.mul_le_mul_left _ he)

end
end Frontier.Frequency
