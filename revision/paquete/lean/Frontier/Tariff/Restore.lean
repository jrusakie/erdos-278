import Frontier.Tariff.Programs

/-! Any minimizing choice of right record in either program works
with any of its placements. The caller only needs to recover one
specific left record, then perform the prescribed joint repaint. -/
namespace Frontier.Tariff
open Finset Separation Menu
open scoped Classical
noncomputable section
open _root_.Frontier.Alternative
variable {d k p q : ℕ} {u v z : Vector} {L R : Finset Vector}
variable {I : Type*} {n : I → ℕ} {s t : Finset I} {x : ℕ}
variable {H : ℕ} [DecidableEq I]

theorem pick {c : ℝ} {w : Pattern d → ℝ}
    (h : Selected k d L v c) (hw : Calibrated k v w) :
    ∃ i : Bid d L, price w (bank d L i) ≤ c := by
  by_cases hn : Nonempty (Bid d L)
  · obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => price w (bank d L i)) univ_nonempty
    exact ⟨i,h w _ hw (fun j => hi j (mem_univ _))⟩
  have he := h w (c+1) hw (fun i => (hn ⟨i⟩).elim)
  exact (not_le_of_gt (lt_add_one c) he).elim

theorem recover (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hg : (spanOf n s).gcd (spanOf n t) = d)
    (hl : Basis d (universeOf n s d) L) (hr : Basis d (universeOf n t d) R)
    (he : Exact (spanOf n s) (spanOf n t) d L R H)
    (b : I → ℕ) (hv : Selected (spanOf n t/d) d L (profile n t d b) H) :
    ∃ c : I → ℕ, ∃ i : Bid d L, ∀ a : I → ℕ, profile n s d a = i.1.val →
      profile n (s ∪ t) 1 (stitch s a (repaint n (spanOf n t) d b c i.2.val)) 0 = H := by
  obtain ⟨w,hw,c,hc⟩ := actual hn hst hg L b
  obtain ⟨i,hi⟩ := pick hv hw
  refine ⟨c,i,fun a ha => ?_⟩
  rw [hc i a ha] at hi
  refine le_antisymm (by exact_mod_cast hi) ?_
  rw [← clear_size]
  exact ((iff_exact hn hst hg hl hr).mpr he).1 _

end
end Frontier.Tariff
