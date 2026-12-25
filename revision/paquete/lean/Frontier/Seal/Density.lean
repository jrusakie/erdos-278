import Frontier.Seal.Graph

/-! Natural density characterization, now including negative labels. -/
namespace Frontier.Seal
open Finset Orbit Menu
open scoped Classical
noncomputable section
variable {s t u : Finset ℕ} {a b c : Vector} {d k : ℕ}

def Degrees (s : Finset ℕ) (x : ℕ → ℤ) (y : ↥s → ℤ) :=
  ∀ i j : ↥s, ∀ e : ℕ, e ∣ i.val → e ∣ j.val →
    (x i.val ≡ x j.val [ZMOD e] ↔ y i ≡ y j [ZMOD e])

def Meetings (s : Finset ℕ) (x : ℕ → ℤ) (y : ↥s → ℤ) :=
  ∀ i j : ↥s,
    (x i.val ≡ x j.val [ZMOD i.val.gcd j.val] ↔ y i ≡ y j [ZMOD i.val.gcd j.val])

def Characterizes (s : Finset ℕ) (x : ℕ → ℤ) :=
  ∀ y : ↥s → ℤ, (Prescribe.den s y ↔ Meetings s x y) ∧ (Prescribe.den s y ↔ Degrees s x y)

theorem integer {x : ℕ → ℤ} (hs : ∀ i ∈ s, 0 < i)
    (hx : ∀ i ∈ s, (a i : ℤ) ≡ x i [ZMOD i]) (ha : Unique s a) :
    Characterizes s x := by
  intro y
  let m := fun i : ↥s => i.val
  have hn : ∀ i, 0 < m i := fun i => hs _ i.property
  have hh (i : ↥s) (e : ℕ) (h : e ∣ i.val) : (a i.val : ℤ) ≡ x i.val [ZMOD e] :=
    (hx i.val i.property).of_dvd (by exact_mod_cast h)
  let b := Prescribe.nat s y
  have he (i j : ↥s) (e : ℕ) (hi : e ∣ i.val) (hj : e ∣ j.val) :
      (a i.val ≡ a j.val [MOD e] ↔ b i.val ≡ b j.val [MOD e]) ↔
      (x i.val ≡ x j.val [ZMOD e] ↔ y i ≡ y j [ZMOD e]) := by
    refine iff_congr ?_ ?_
    · rw [← Int.natCast_modEq_iff]
      exact ⟨fun h => (hh i e hi).symm.trans (h.trans (hh j e hj)),
        fun h => (hh i e hi).trans (h.trans (hh j e hj).symm)⟩
    rw [show b i.val = Frontier.reduce m y i from dite_eq_left i.property,
      show b j.val = Frontier.reduce m y j from dite_eq_left j.property]
    exact Prescribe.reduced_iff hn y i j hi hj
  have hl (i) (hi : i ∈ s) : Family.size i = i := max_eq_right (hs i hi)
  have hg (i j : ↥s) := he i j _ (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  rw [Prescribe.optimal hs]
  refine ⟨(ha b).1.trans ⟨?_,?_⟩,(ha b).2.trans ⟨?_,?_⟩⟩
  · intro h i j
    apply (hg i j).mp
    simpa only [hl _ i.property,hl _ j.property] using h _ i.property _ j.property
  · intro h i hi j hj
    rw [hl _ hi,hl _ hj]
    exact (hg ⟨i,hi⟩ ⟨j,hj⟩).mpr (h _ _)
  · intro h i j e hi hj
    exact (he i j e hi hj).mp (h _ i.property _ j.property e (by rwa [hl _ i.property])
      (by rwa [hl _ j.property]))
  intro h i hi j hj e hi' hj'
  rw [hl _ hi] at hi'
  rw [hl _ hj] at hj'
  exact (he ⟨i,hi⟩ ⟨j,hj⟩ e hi' hj').mpr (h _ _ _ hi' hj')

theorem prescribe (hs : Private Family.size s d) (a : ℕ → ℤ) (k : ℕ) :
    ∃ (t : Finset ℕ) (b : ℕ → ℤ), Extra s t d k ∧ Private Family.size (s ∪ t) d ∧
      (P s).gcd (P t) = d ∧ (∀ i ∈ s, b i = a i) ∧ Characterizes (s ∪ t) b := by
  let w (i : ℕ) := (a i % (i:ℤ)).toNat
  obtain ⟨t,c,ht,hc,h⟩ := strong hs w k
  let b := fun i => if i ∈ s then a i else (c i : ℤ)
  have hp (i) (hi : i ∈ s) : 0 < i := by
    by_contra! hh
    have := hs.large i hi
    rw [Nat.eq_zero_of_le_zero hh,rest,Family.size] at this
    simp at this
  have hl (i) (hi : i ∈ s ∪ t) : 0 < i :=
    (mem_union.mp hi).elim (hp i) fun h => Nat.zero_lt_of_lt (ht.far _ h)
  refine ⟨t,b,ht,ht.merge hs,ht.shared hs.divides,fun i hi => ite_eq_left hi,integer hl ?_ h⟩
  intro i hi
  unfold b
  split
  · rename_i hmem
    rw [hc i hmem,show w i = (a i % (i:ℤ)).toNat from rfl,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (hl i hi).ne'))]
    simp only [Int.ModEq,Int.emod_emod]
  exact Int.ModEq.refl _

end
end Frontier.Seal
