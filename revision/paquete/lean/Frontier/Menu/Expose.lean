import Frontier.Menu.Minimum
import Frontier.Packing.Exact

/-! Each necessary class is forced by a genuine continuation. -/
namespace Frontier.Menu
open Finset Relabel Separation
open scoped Classical
noncomputable section
variable {P d k B : ℕ} {u v z : Vector} {A U W : Set Vector}

def Exposed (P d k : ℕ) (A : Set Vector) (v : Vector) :=
  ∃ s : Finset ℕ, (∀ i ∈ s, k < i) ∧ spanOf id s ∈ s ∧ P.gcd (spanOf id s) = d ∧
    ∃ b : ℕ → ℕ, ∀ u ∈ A, ∀ c : ℕ → ℕ,
      observe id s (spanOf id s) (fun x => u (x%d)) c ≤
        observe id s (spanOf id s) (fun x => v (x%d)) b → Equivalent d v u

theorem test (hp : 0 < P) (hd : d ∣ P) :
    Exposed P d k A v ↔ ¬ PriceLe d {u | u ∈ A ∧ ¬ Equivalent d v u} v := by
  rw [← Packing.exact_sets (k := k) hp hd]
  constructor
  · rintro ⟨s,hs,hm,hg,b,hb⟩ h
    obtain ⟨u,hu,c,hc⟩ := h _ hs hm hg b
    exact hu.2 (hb _ hu.1 _ hc)
  intro h
  unfold Packing.Sets Packing.Answers at h
  push Not at h
  obtain ⟨s,hs,hm,hg,b,hb⟩ := h
  exact ⟨s,hs,hm,hg,b,fun u hu c hc => by
    by_contra he
    exact (hb u ⟨hu,he⟩ c).not_ge hc⟩

theorem pass (hd : 0 < d) (hu : Equivalent d v u) (hz : Equivalent d u z) : Equivalent d v z := by
  have hh := (rigidity hd).mpr hu
  have hh' := (rigidity hd).mpr hz
  exact (rigidity hd).mp ⟨hh.1.trans (by rintro _ rfl; exact hh'.1),
    hh'.2.trans (by rintro _ rfl; exact hh.2)⟩

theorem reverse (hd : 0 < d) (hu : Equivalent d v u) : Equivalent d u v :=
  (rigidity hd).mp ((rigidity hd).mpr hu).symm

theorem forced (hp : 0 < P) (hd : d ∣ P) (hB : ∀ z ∈ A, mass d z ≤ B)
    (hu : Reduced d U) (hU : U ⊆ A) (hg : Generates d U A) (hv : v ∈ A) :
    Exposed P d k A v ↔ ∃ z ∈ U, Equivalent d v z := by
  have hpos := Nat.pos_of_dvd_of_pos hd hp
  rw [test hp hd]
  constructor
  · intro hn
    by_contra! h
    apply hn
    apply (hg _ hv).trans
    intro z hz
    exact PriceLe.refl ⟨hU hz,h z hz⟩
  rintro ⟨z,hz,hvz⟩ h
  let W := {u | u ∈ A ∧ ¬ Equivalent d v u}
  have hw : PriceLe d W z := ((rigidity hpos).mpr hvz).2.trans (by rintro _ rfl; exact h)
  obtain ⟨x,hx,he⟩ := must hpos (hB z (hU hz)) (fun x hx => hB x hx.1) (hu z hz) hw
    (fun x hx => hg x hx.1)
  exact hx.2 (pass hpos hvz he)

end
end Frontier.Menu
