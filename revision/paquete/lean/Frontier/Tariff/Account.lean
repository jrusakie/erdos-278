import Frontier.Tariff.Count
namespace Frontier.Tariff
open Finset Separation Menu
open scoped Classical
noncomputable section
open _root_.Frontier.Alternative
variable {d k p q : ℕ} {u v z : Vector} {L R : Finset Vector}
variable {I : Type*} {n : I → ℕ} {s t : Finset I} {x : ℕ}

theorem tariff (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n t) (b : I → ℕ) :
    ∃ w : Pattern d → ℕ, Calibrated (spanOf n t / d) (profile n t d b) (lift w) ∧
      ∃ c : I → ℕ, ∀ u φ, dot w (column d u φ) =
        observe n t (spanOf n t) (fun x => u (x % d)) (repaint n (spanOf n t) d b c φ) := by
  have hq := span_pos hn t
  have h := Nat.pos_of_dvd_of_pos hd hq
  choose c _ hc using fun i => pack_repr hq hd (b i)
  have ht : ∀ i ∈ t, n i ∣ spanOf n t := fun _ hi => dvd_lcm hi
  obtain ⟨w,hw,hh⟩ := count (m:=spanOf n t / d) h (active n t d b c)
    (fun z _ => legal_active n t h b c z)
  refine ⟨w,collect hw ?_,c,?_⟩
  · intro u
    rw [hh,← base_price hq hd ht b c hc,read h]
    rfl
  intro u φ
  rw [hh,price_identity hq hd ht]

end
end Frontier.Tariff
