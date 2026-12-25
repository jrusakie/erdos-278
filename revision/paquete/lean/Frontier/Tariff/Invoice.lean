import Frontier.Tariff.Account
import Frontier.Relax.Merge
import Frontier.Cut.Defect

/-! A placement of a right record gives a calibrated price. Every
answer of the left bank is attained by repainting this very placement. -/
namespace Frontier.Tariff
open Finset Separation Menu
open scoped Classical
noncomputable section
open _root_.Frontier.Alternative
variable {d k p q : ℕ} {u v z : Vector} {L R : Finset Vector}
variable {I : Type*} {n : I → ℕ} {s t : Finset I} {x : ℕ}
variable {H : ℕ} [DecidableEq I]

theorem actual (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hg : (spanOf n s).gcd (spanOf n t) = d)
    (L : Finset Vector) (b : I → ℕ) :
    ∃ w : Pattern d → ℕ, Calibrated (spanOf n t / d) (profile n t d b) (lift w) ∧
      ∃ c : I → ℕ, ∀ i : Bid d L, ∀ a : I → ℕ, profile n s d a = i.1.val →
        price (lift w) (bank d L i) =
          ↑(profile n (s ∪ t) 1
            (stitch s a (repaint n (spanOf n t) d b c i.2.val)) 0) := by
  obtain ⟨w,hw,c,hc⟩ := tariff hn (show d ∣ spanOf n t by rw [← hg]; exact Nat.gcd_dvd_right _ _) b
  refine ⟨w,hw,c,?_⟩
  intro i a ha
  have he := observe_glue hn hst a (repaint n (spanOf n t) d b c i.2.val)
  dsimp only at he
  rw [hg,ha] at he
  unfold lift bank
  rw [price_nat,hc,he]

theorem lower (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hg : (spanOf n s).gcd (spanOf n t) = d)
    (hl : (↑L : Set Vector) ⊆ universeOf n s d)
    (hr : (↑R : Set Vector) ⊆ universeOf n t d)
    (hh : MinimumHoles n (s ∪ t) H) :
    ∀ v ∈ R, ∃ w : Pattern d → ℕ, Calibrated (spanOf n t / d) v (lift w) ∧
      Guarantee L (lift w) H := by
  intro v hv
  obtain ⟨b,rfl⟩ := hr hv
  obtain ⟨w,hw,c,hc⟩ := actual hn hst hg L b
  refine ⟨w,hw,?_⟩
  intro i
  obtain ⟨a,ha⟩ := hl i.1.property
  rw [hc i a ha,← clear_size]
  exact_mod_cast hh.1 _

end
end Frontier.Tariff
