import Frontier.Counter.Mix
import Frontier.Counter.Partial

namespace Frontier.Counter
open Finset
open scoped Classical
noncomputable section
open Partial
variable {f : Vector}

theorem distinct {a : Vector} (h : Pull 4 a v f) (x y : ℕ)
    (hx : x ∈ live 4 a) (hy : y ∈ live 4 a) (hne : x ≠ y) :
    f x < 4 ∧ f y < 4 ∧ f x ≠ f y :=
  ⟨Relabel.lt (h.1 x hx),Relabel.lt (h.1 y hy),fun e => hne (injection h hx hy e)⟩

theorem large_u (h : Pull 4 u v f) : 24 ≤ charge 4 u f w := by
  obtain ⟨h0,h2,hn⟩ := distinct h 0 2 (by decide) (by decide) (by decide)
  have he : ∀ i j : Fin 4, i.val ≠ j.val → 1 ≤ w i.val + w j.val := by decide
  have hh := he ⟨_,h0⟩ ⟨_,h2⟩ hn
  change 1 ≤ w (f 0) + w (f 2) at hh
  rw [charge,live,sum_filter]
  simp [sum_range_succ,u,four]
  omega

theorem large_z (h : Pull 4 z v f) : 24 ≤ charge 4 z f w := by
  obtain ⟨h1,h3,hn⟩ := distinct h 1 3 (by decide) (by decide) (by decide)
  have h0 := Relabel.lt (h.1 0 (by decide))
  have he : ∀ i j k : Fin 4, i.val ≠ j.val →
      (k.val ≡ i.val [MOD 2] → 0 ≡ 1 [MOD 2]) →
      (k.val ≡ j.val [MOD 2] → 0 ≡ 3 [MOD 2]) → w i.val + w j.val = 3 := by decide
  have hh := he ⟨_,h1⟩ ⟨_,h3⟩ ⟨_,h0⟩ hn
      (h.2 0 (by decide) 1 (by decide) 2 (by decide))
      (h.2 0 (by decide) 3 (by decide) 2 (by decide))
  change w (f 1) + w (f 3) = 3 at hh
  rw [charge,live,sum_filter]
  simp [sum_range_succ,z,four]
  omega

theorem gap : PriceLe 4 U v ∧ ¬ Pass 4 U v := by
  refine ⟨cheaper,fun h => ?_⟩
  obtain ⟨a,ha,f,hf,hw⟩ := h w
  have hh : charge 4 v id w = 21 := by decide
  have hl : 24 ≤ charge 4 a f w := by
    rcases (show a = u ∨ a = z by simpa [U] using ha) with rfl|rfl
    · exact large_u hf
    exact large_z hf
  omega

end
end Frontier.Counter
