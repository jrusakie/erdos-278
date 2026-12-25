import Frontier.Tariff.Account
import Frontier.Rays.Grid

/-! A law gives weights to sets of low tags. It records the profile
under any simultaneous repaint. There is no high period in the data. -/
namespace Frontier.Frequency
open Finset Menu Rays Tariff Separation
open scoped Classical
noncomputable section
variable {d e f p q D : ℕ} {u v z : Vector} {L R S : Finset Vector}
variable {I : Type*} {n a b : I → ℕ} {s t : Finset I}
abbrev Law (e : ℕ) := Pattern e → ℕ

def view (w : Law e) (φ : Ink) : Vector :=
  fun i => if i < e then dot w (column e (token i) φ) else 0

theorem trimmed (w : Law e) (φ : Ink) : Relax.Trim e (view w φ) :=
  fun _ h => ite_eq_right h

theorem paint (w : Law e) (φ : Ink) :
    ∃ ψ ∈ paints e, view w ψ = view w φ := by
  obtain ⟨ψ,hψ,h⟩ := paint_normal φ e
  exact ⟨ψ,hψ,funext fun i => by simp only [view,h]⟩

theorem entry (w : Law e) (φ : Ink) {i : ℕ} (hi : i < e) :
    view w φ i = ∑ T : Pattern e, if Miss T.val φ i then w T else 0 := by
  rw [view,ite_eq_left hi]
  refine sum_congr rfl fun T _ => ?_
  unfold column response
  rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
  · simp [token]
  intro y _ h
  simp [token,Ne.symm h]

theorem change (φ : Ink) (i : ℕ) : Rate (fun w : Law e => view w φ i) := by
  intro m k x y
  dsimp only
  by_cases hi : i < e
  · rw [entry _ _ hi,entry _ _ hi,entry _ _ hi,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by split <;> simp [mix]
  simp [view,hi]

theorem multiply (D : ℕ) (w : Law e) (φ : Ink) :
    view (fun t => D*w t) φ = scale D (view w φ) :=
  funext fun _ => hz (change φ _) D w

theorem exists_law (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n s)
    (hu : u ∈ universeOf n s d) :
    ∃ w : Law d, view w Prod.snd = u ∧ ∀ φ, view w φ ∈ universeOf n s d := by
  obtain ⟨a,rfl⟩ := hu
  obtain ⟨w,hw,c,hc⟩ := tariff hn hd a
  have he := Nat.pos_of_dvd_of_pos hd (span_pos hn _)
  refine ⟨w,?_,fun φ => ⟨repaint n (spanOf n s) d a c φ,?_⟩⟩
  · funext i
    by_cases hi : i < d
    · have h := hw.2.2 i hi
      rw [entry _ _ hi]
      simp only [load,lift] at h
      exact_mod_cast h
    rw [trimmed w _ i hi,Relax.real_trim hn hd a i hi]
  funext i
  by_cases hi : i < d
  · rw [view,ite_eq_left hi,hc,read he,token_cost hi]
    rfl
  rw [trimmed w _ i hi,Relax.real_trim hn hd _ i hi]

end
end Frontier.Frequency
