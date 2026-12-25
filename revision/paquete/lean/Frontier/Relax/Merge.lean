import Frontier.Relax.Box
import Frontier.Relax.Repair

/-! A purely numerical parent menu. The left input is enlarged by a
finite relaxation, the right input is kept. -/
namespace Frontier.Relax
open Finset Relabel Menu Orbit
open scoped Classical
noncomputable section
variable {I : Type*} {n : I → ℕ} {s t : Finset I} {d p q : ℕ}
variable {u v z : Vector} {U W A : Set Vector} {S : Finset Vector}
variable {L R : Finset Vector}

def merge (p q d : ℕ) (L R : Finset Vector) : Finset Vector :=
  ((relax p (p.gcd (q.lcm d)) (↑L)) ×ˢ R).image (fun x => combine p q d x.1 x.2)

theorem mem_merge : z ∈ merge p q d L R ↔
    ∃ u ∈ relax p (p.gcd (q.lcm d)) (↑L), ∃ v ∈ R, z = combine p q d u v := by
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,hm,rfl⟩ := mem_image.mp h
    exact ⟨u,(mem_product.mp hm).1,v,(mem_product.mp hm).2,rfl⟩
  rintro ⟨u,hu,v,hv,rfl⟩
  exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,rfl⟩

theorem concrete (h : Basis d (universeOf n t d) R) :
    Supports n t d {a | profile n t d a ∈ R} := by
  apply (supports_iff _ _ _ _).mpr
  intro v hv
  apply (h.2.1 v hv).trans
  intro z hz
  obtain ⟨a,rfl⟩ := h.1 hz
  exact PriceLe.refl ⟨a,hz,rfl⟩

variable [DecidableEq I]

theorem covers (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : d ∣ spanOf n (s ∪ t))
    (hl : Basis (transfer n s t d) (universeOf n s (transfer n s t d)) L)
    (hr : Basis (transfer n t s d) (universeOf n t (transfer n t s d)) R) :
    Generates d (↑(merge (spanOf n s) (spanOf n t) d L R)) (universeOf n (s ∪ t) d) := by
  rintro _ ⟨a,rfl⟩ m T hT
  obtain ⟨b,hb,c,φ,_,he⟩ := shift_left hn hst.symm
    (show d ∣ spanOf n (t ∪ s) by rwa [union_comm]) a a Prod.snd m T hT (concrete hr)
  have hc := present hn (show transfer n s t d ∣ spanOf n s from Nat.gcd_dvd_left _ _) hl.1 hl.2.1 c
  rw [← reverse_stitch hst c b, splice hn hst hd, union_comm t s, Cut.stitch_self] at he
  exact ⟨_,mem_merge.mpr ⟨_,hc,_,hb,rfl⟩,φ,he⟩

theorem replaceable (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : d ∣ spanOf n (s ∪ t))
    (hl : Basis (transfer n s t d) (universeOf n s (transfer n s t d)) L)
    (hr : Basis (transfer n t s d) (universeOf n t (transfer n t s d)) R) :
    Generates d (universeOf n (s ∪ t) d) (↑(merge (spanOf n s) (spanOf n t) d L R)) := by
  intro z hz
  obtain ⟨x,hx,w,hw,rfl⟩ := mem_merge.mp hz
  obtain ⟨b,rfl⟩ := hr.1 hw
  have he : transfer n s t d ∣ spanOf n s := Nat.gcd_dvd_left _ _
  have hp := Nat.pos_of_dvd_of_pos he (span_pos hn s)
  obtain ⟨hc,hi⟩ := (rule hp (boxed hn he hl.1)).mp hx
  apply (repair hn hd hl.1 (mem_box.mp hc).1 hi b).trans
  exact fun _ h => PriceLe.refl (genuine hn hst hd hl.1 b h)

end
end Frontier.Relax
