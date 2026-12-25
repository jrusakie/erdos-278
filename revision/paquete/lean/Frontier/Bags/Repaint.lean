import Frontier.Bags.Aligned
import Frontier.Orbit.Two

/-! Literal equality on the intersection and the old congruence
pattern everywhere. Test compatibility by a matrix of gcds. -/
namespace Frontier.Bags
open Finset Sieve
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c : I → ℕ} {S A B U V : Finset I}
variable {F K : Finset (Finset I)} {i j : I} {d r p q t h w : ℕ}

def matchOn (d : ℕ) (S : Finset I) (a b : I → ℕ) := ∀ i ∈ S, ∀ j ∈ S,
  Orbit.label d (a i) (a j) = Orbit.label d (b i) (b j)

theorem match_iff : matchOn d S a b ↔ Equal d S a b := by
  constructor
  · intro hm i hi j hj e he _
    rw [← Orbit.divides_label he,← Orbit.divides_label he,hm i hi j hj]
  intro hh i hi j hj
  have he (e) (hu : e ∣ d) :
      e ∣ Orbit.label d (a i) (a j) ↔ e ∣ Orbit.label d (b i) (b j) :=
    (Orbit.divides_label hu).trans ((hh i hi j hj e hu hu).trans (Orbit.divides_label hu).symm)
  exact Nat.dvd_antisymm ((he _ (Nat.gcd_dvd_left _ _)).mp (dvd_refl _))
    ((he _ (Nat.gcd_dvd_left _ _)).mpr (dvd_refl _))

def recode (r h : ℕ) (S : Finset I) (a b : I → ℕ) (i : I) :=
  Nat.chineseRemainderOfFinset
    (fun p => if hp : 0 < p then reword hp h S a b i else 0)
    (fun p => p^h) r.primesLE
    (fun _ hp => pow_ne_zero _ (Nat.mem_primesLE.mp hp).2.ne_zero)
    (fun _ ha _ hb hab => Nat.Coprime.pow _ _
      ((Nat.coprime_primes (Nat.mem_primesLE.mp ha).2 (Nat.mem_primesLE.mp hb).2).mpr hab))

def repaint (r h : ℕ) (S : Finset I) (a b : I → ℕ) (i : I) :=
  if i ∈ S then b i else (recode r h S a b i).val

theorem literal (r h : ℕ) (S : Finset I) (a b : I → ℕ) (hi : i ∈ S) :
    repaint r h S a b i = b i := ite_eq_left hi

theorem translated (he : Equal (Sieve.alphabet r h) S a b) (i : I)
    (hp : p ∈ r.primesLE) (ht : t ≤ h) :
    repaint r h S a b i ≡ reword (Nat.mem_primesLE.mp hp).2.pos h S a b i [MOD p^t] := by
  obtain ⟨hl,hu⟩ := Nat.mem_primesLE.mp hp
  rw [repaint]
  split
  next hi =>
    exact (agree hu.pos he hi ((pow_dvd_pow _ ht).trans (included hu hl h)) ht).symm
  have hh := (recode r h S a b i).property p hp
  rw [dite_eq_left hu.pos] at hh
  exact hh.of_dvd (pow_dvd_pow _ ht)

theorem repainted (he : Equal (Sieve.alphabet r h) S a b) (U : Finset I) :
    Equal (Sieve.alphabet r h) U a (repaint r h S a b) := by
  intro i _ j _ d hd _
  apply all_powers _ hd
  intro p hp t ht
  have ha := translated he i hp ht
  have hb := translated he j hp ht
  have hh := moving (Nat.mem_primesLE.mp hp).2.pos S a b i j ht
  exact ⟨fun h₁ => ha.trans ((hh.mp h₁).trans hb.symm),
    fun h₁ => hh.mpr (ha.symm.trans (h₁.trans hb))⟩

end
end Frontier.Bags
