import Frontier.Balance.Physical

/-! Extensions that preserve the independent product model. -/
namespace Frontier.Seal
open Finset Orbit Menu
open scoped Classical
noncomputable section
variable {s t u : Finset ℕ} {a b c : Vector} {d k : ℕ}

def P (s : Finset ℕ) := spanOf Family.size s
def high (d : ℕ) := rest Family.size d
def low (d : ℕ) := lowSize Family.size d

structure Extra (s t : Finset ℕ) (d k : ℕ) : Prop where
  far : ∀ i ∈ t, k < i
  new : Disjoint s t
  rows : Private Family.size t d
  away : ∀ i ∈ t, (high d i).Coprime (P s)

theorem sub {s t : Finset ℕ} (h : s ⊆ t) : P s ∣ P t :=
  Finset.lcm_dvd fun _ hi => dvd_lcm (h hi)

theorem high_dvd {i : ℕ} (hi : i ∈ s) (d : ℕ) : high d i ∣ P s :=
  (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (Family.size i) d)).trans (dvd_lcm hi)

theorem Extra.merge (h : Extra s t d k) (hs : Private Family.size s d) :
    Private Family.size (s ∪ t) d := by
  refine ⟨Family.positive,hs.divides.trans (sub (subset_union_left ..)),?_,?_⟩
  · intro i hi
    exact (mem_union.mp hi).elim (hs.large i) (h.rows.large i)
  intro i hi j hj hn
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
  · exact hs.sep _ hi _ hj hn
  · exact ((h.away j hj).of_dvd_right (high_dvd hi d)).symm
  · exact (h.away i hi).of_dvd_right (high_dvd hj d)
  exact h.rows.sep _ hi _ hj hn

theorem Extra.chain (h : Extra s t d k) (g : Extra (s ∪ t) u d k) : Extra s (t ∪ u) d k := by
  have hh : Extra t u d k :=
    ⟨g.far,g.new.mono_left (subset_union_right ..),g.rows,fun i hi =>
      (g.away i hi).of_dvd_right (sub (subset_union_right ..))⟩
  refine ⟨fun i hi => (mem_union.mp hi).elim (h.far i) (g.far i),
    disjoint_union_right.mpr ⟨h.new,g.new.mono_left (subset_union_left ..)⟩,hh.merge h.rows,?_⟩
  intro i hi
  exact (mem_union.mp hi).elim (h.away i) fun h' =>
    (g.away i h').of_dvd_right (sub (subset_union_left ..))

theorem Extra.shared (h : Extra s t d k) (hd : d ∣ P s) :
    (P s).gcd (P t) = d := by
  have hl := h.rows
  have he : P t = d * ∏ i ∈ t, high d i := by
    have hu : spanOf (rest Family.size d) t = ∏ i ∈ t, high d i :=
      lcm_eq_prod (fun i hi j hj => hl.sep _ hi _ hj)
    rw [← hu,Cut.span_rest Family.positive hl.divides,Nat.mul_div_cancel' hl.divides]
    rfl
  have hc : (∏ i ∈ t, high d i).Coprime (P s) := Nat.coprime_prod_left_iff.mpr h.away
  rw [he,Nat.gcd_comm,hc.gcd_mul_right_cancel,Nat.gcd_eq_left hd]

theorem product_rows (h : Balance.Allowed k (P s) t) (hd : 0 < d)
    (ht : t.Nonempty) (hs : Disjoint s (Balance.rows d t)) :
    Extra s (Balance.rows d t) d k := by
  refine ⟨h.far hd,hs,Balance.private_rows hd h.indep ht,?_⟩
  intro i hi
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  rw [high,(Balance.low hd (h.indep.large _ hp)).2.2]
  exact (h.fresh _ hp).2

end
end Frontier.Seal
