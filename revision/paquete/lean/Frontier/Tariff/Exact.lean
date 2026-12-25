import Frontier.Tariff.Invoice

/-! The certificate mentions only the periods and numerical menus.
It is equivalent to the full extremum with arbitrary placements. -/
namespace Frontier.Tariff
open Finset Separation Menu
open scoped Classical
noncomputable section
open _root_.Frontier.Alternative
variable {d k p q : ℕ} {u v z : Vector} {L R : Finset Vector}
variable {I : Type*} {n : I → ℕ} {s t : Finset I} {x : ℕ}
variable {H : ℕ} [DecidableEq I]

def Exact (p q d : ℕ) (L R : Finset Vector) (H : ℕ) :=
  (∀ v ∈ R, ∃ w : Pattern d → ℕ, Calibrated (q/d) v (lift w) ∧ Guarantee L (lift w) H) ∧
  ∃ v ∈ R, ∃ u ∈ Relax.box p d, ∃ r, Mix (bank d L) (column d u Prod.snd) r ∧
    (∑ x ∈ range d, u x * v x) = H

theorem unique {K : ℕ} (h : Exact p q d L R H) (h' : Exact p q d L R K) : H = K := by
  have cmp {a b : ℕ} (ha : Exact p q d L R a) (hb : Exact p q d L R b) : a ≤ b := by
    obtain ⟨v,hv,u,_,_,hm,he⟩ := hb.2
    obtain ⟨_,hw,hg⟩ := ha.1 v hv
    have hh := weak hw hg (rational hm)
    rw [cost_nat,he] at hh
    exact_mod_cast hh
  exact le_antisymm (cmp h h') (cmp h' h)

theorem realize (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hg : (spanOf n s).gcd (spanOf n t) = d)
    (hr : Basis d (universeOf n t d) R) (hh : MinimumHoles n (s ∪ t) H) :
    ∃ b : I → ℕ, profile n t d b ∈ R ∧
      ∃ a : I → ℕ, (∑ x ∈ range d, profile n s d a x * profile n t d b x) = H := by
  obtain ⟨z,hz⟩ := hh.2
  obtain ⟨b,hb,a,ha⟩ := substitute hn hst.symm z z {b | profile n t d b ∈ R}
    (by dsimp only; rw [Nat.gcd_comm,hg]; exact Relax.concrete hr z)
  refine ⟨b,hb,a,?_⟩
  rw [clear_size] at hz
  rw [← reverse_stitch hst a b,Cut.stitch_self,union_comm t s,hz] at ha
  have hl := hh.1 (stitch s a b)
  rw [clear_size] at hl
  have he := le_antisymm ha hl
  have hd : 0 < d := hg ▸ Nat.gcd_pos_of_pos_left _ (span_pos hn s)
  rw [observe_glue hn hst,hg,read hd] at he
  exact he

theorem iff_exact (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hg : (spanOf n s).gcd (spanOf n t) = d)
    (hl : Basis d (universeOf n s d) L) (hr : Basis d (universeOf n t d) R) :
    MinimumHoles n (s ∪ t) H ↔ Exact (spanOf n s) (spanOf n t) d L R H := by
  have he {K : ℕ} (hk : MinimumHoles n (s ∪ t) K) :
      Exact (spanOf n s) (spanOf n t) d L R K := by
    obtain ⟨b,hb,a,ha⟩ := realize hn hst hg hr hk
    have hD : d ∣ spanOf n s := hg ▸ Nat.gcd_dvd_left _ _
    have hd := Nat.pos_of_dvd_of_pos hD (span_pos hn s)
    obtain ⟨r,h⟩ := (certificate hd).mp (hl.2.1 _ ⟨a,rfl⟩)
    exact ⟨lower hn hst hg hl.1 hr.1 hk,_,hb,_,Relax.member hn hD a,r,h,ha⟩
  refine ⟨he,fun h => ?_⟩
  obtain ⟨K,hK⟩ := Cut.available hn (s ∪ t)
  exact unique (he hK) h ▸ hK

end
end Frontier.Tariff
