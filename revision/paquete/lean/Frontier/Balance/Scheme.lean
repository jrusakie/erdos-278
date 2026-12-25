import Frontier.Balance.Zone

/-! All hypotheses of the two-scale descent now hold for genuine
finite sets of private factors. -/
namespace Frontier.Balance
open Finset
open scoped Classical
noncomputable section
open Reserve Real
variable {J : Type} [Fintype J] [Nonempty J] {C : Chart J} {R : ℕ → Prop} {k B : ℕ}
variable {X S T η : ℝ} {r : J → ℝ} {Z : Finset (J → ℝ)}
variable {A : Finset (J → ℕ)} {v : J → ℕ}

theorem advance (h : Room C R k η X) (hk : 1 ≤ k)
    (hl : Valid C R k B X v A S r Z) (ht : Next C S T) :
    ∃ t Y, Valid C R k B X v A T t Y ∧ ∀ y ∈ Y, Near C.K T y ∧
      ∃ z ∈ Z, ∃ f, Moves r t z y f := by
  obtain ⟨s,a,N,he,rfl,hs,hx,hr,hb,hn⟩ := hl
  obtain ⟨h₁,_,h₂,h₃⟩ := ht.bounds hs
  obtain ⟨q,L,hL,hp,hi,hq,hw⟩ := h.full hk hs hx ht hr hn hb
  obtain ⟨c,hc⟩ := raw_extend hi hq v a
  let t (i : J) := r i - Forcing.w (q i)
  have heq : t = raw (s ∪ univ.image q) v c := by rw [hc,← he]
  have hx' : X ≤ 1/T := hx.trans (one_div_le_one_div_of_le h₁ (by linarith))
  refine ⟨t,zone A (s ∪ univ.image q) C.K T t,
    ⟨_,_,L,heq,rfl,h₁,hx',hw,hp,hL⟩,?_⟩
  intro y hy
  obtain ⟨hnear,hne,u,hu,b,rfl⟩ := mem_zone.mp hy
  have hm := raw_step hi hq u b r
  have hK : 0 ≤ C.K := by linarith [C.ratio.large]
  refine ⟨hnear,raw s u b,mem_zone.mpr ⟨?_,?_,u,hu,b,rfl⟩,_,hm⟩
  · exact before (hr.frame hs) (hw.frame h₁) hK h₃ hm hnear
  intro had
  exact hne (had.step C.ratio (hr.frame hs) (hw.frame h₁) h₂ hnear hm)

theorem game (h : Room C R k η X) (hr : Plenty R) (hv : ∀ i, 0 < v i)
    (hk : 1 ≤ k) (hb : 0 < B) (h₂ : 2 ∣ B) (hu : ∀ u ∈ A, ∀ i, 0 < u i) :
    Scheme C.K C.μ (Valid C R k B X v A) := by
  refine ⟨C.ratio,?_,?_,start h hr hv hb A,?_⟩
  · rintro _ _ _ ⟨_,_,_,_,_,hs,_,hh,_⟩
    exact hh.frame hs
  · rintro _ _ _ ⟨_,_,_,_,rfl,_,_,_,_,hh⟩ z hz f he
    obtain ⟨_,hne,u,hm,b,rfl⟩ := mem_zone.mp hz
    exact hne (permute (raw_nonzero hh.toAllowed h₂ (hu u hm) b) he)
  exact fun hs T ht => advance h hk hs ht

end
end Frontier.Balance
