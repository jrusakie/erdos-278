import Frontier.Menu.Track

/-! A return to the same column identifies the intervening profile. -/
namespace Frontier.Menu
open Finset Relabel Separation
open scoped Classical
noncomputable section
variable {d : ℕ} {u v z : Vector} {φ ψ χ : Ink} {f g h : ℕ → ℕ}

theorem back (h₁ : Carries d v u f) (h₂ : Carries d u v g)
    {e : ℕ} (he : e ∣ d) :
    ∀ x ∈ live d v, ∀ y ∈ live d v, f x ≡ f y [MOD e] → x ≡ y [MOD e] :=
  (pair_test h₁ he).2 (le_antisymm (pair_test h₁ he).1 (pair_test h₂ he).1)

theorem identify (hf : Carries d v u f) (hg : Carries d v v g) (hh : Carries d u v h)
    (he : ∀ x ∈ live d v, u (f x) = v (g x)) : Equivalent d v u := by
  let r := Function.invFunOn g (↑(live d v))
  have hr : Set.BijOn r (↑(live d v)) (↑(live d v)) := hg.1.symm hg.1.invOn_invFunOn.symm
  have ha (x) (hx : x ∈ live d v) : g (r x) = x := hg.1.invOn_invFunOn.2 hx
  refine ⟨f ∘ r,⟨hf.1.comp hr,?_⟩,?_,?_⟩
  · intro x hx y hy e hed hxy
    apply hf.2 _ (hr.1 hx) _ (hr.1 hy) e hed
    apply back hg hg hed _ (hr.1 hx) _ (hr.1 hy)
    rwa [ha _ hx,ha _ hy]
  · intro x hx
    exact (he _ (hr.1 hx)).trans (congrArg v (ha x hx))
  · intro x hx y hy e hed hxy
    have hu := back hf hh hed _ (hr.1 hx) _ (hr.1 hy) hxy
    have hv := hg.2 _ (hr.1 hx) _ (hr.1 hy) _ hed hu
    rwa [ha _ hx,ha _ hy] at hv

theorem return_eq (hd : 0 < d) (hu : Accepts d v u φ) (hv : Accepts d v v ψ)
    (hb : Accepts d u v χ) (he : column d u φ = column d v ψ) :
    Equivalent d v u := by
  have hf := bijection hd hu (smaller hd hb)
  have hg := bijection hd hv le_rfl
  have hh := bijection hd hb (smaller hd hu)
  apply identify hf hg hh
  intro x hx
  rw [← point hf hx,← point hg hx]
  exact congrFun he ⟨Relabel.pin d v x,(mem_catalogue hd).mpr (legal_pin d v x)⟩

end
end Frontier.Menu
