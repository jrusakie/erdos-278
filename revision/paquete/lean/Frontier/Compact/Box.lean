import Frontier.Compact.Rank
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Fintype.BigOperators

/-! A simultaneous product bound for every subcollection of labels. -/
namespace Frontier.Compact
open Finset
open scoped Classical
noncomputable section

variable {I : Type*}

def Avoid (d : I × I → ℕ) (D : Finset (I × I)) (a : I → ℕ) :=
  ∀ e ∈ D, ¬ a e.1 ≡ a e.2 [MOD d e]

def incident (D : Finset (I × I)) (S : Finset I) :=
  D.filter fun e => e.1 ∈ S ∨ e.2 ∈ S

theorem in_incident {D : Finset (I × I)} {S : Finset I} {e : I × I} :
    e ∈ incident D S ↔ e ∈ D ∧ (e.1 ∈ S ∨ e.2 ∈ S) := by
  rw [incident,mem_filter]

def Cheap (D : Finset (I × I)) (a : I → ℕ) :=
  ∀ S : Finset I, (∏ i ∈ S, (a i+1)) ≤ 2^(incident D S).card

def left (d : I × I → ℕ) (a b : I → ℕ) (e : I × I) : ℤ :=
  ((↑(a e.1-b e.1 : ℕ) : ℤ) - ↑(a e.2-b e.2 : ℕ)) % d e

def right (d : I × I → ℕ) (t : I → ℕ) (e : I × I) : ℤ :=
  ((t e.2 : ℤ) - t e.1) % d e

def mix (a b t : I → ℕ) (i : I) := a i - b i + t i

theorem conflict (d : I × I → ℕ) (a b t : I → ℕ) (e : I × I) :
    left d a b e = right d t e ↔ mix a b t e.1 ≡ mix a b t e.2 [MOD d e] := by
  change _ ≡ _ [ZMOD (d e:ℤ)] ↔ _
  rw [Int.modEq_iff_dvd,Nat.modEq_iff_dvd]
  unfold mix
  simp only [Nat.cast_add]
  rw [show (t e.2:ℤ) - t e.1 - (↑(a e.1-b e.1:ℕ) - ↑(a e.2-b e.2:ℕ)) =
    ↑(a e.2-b e.2:ℕ) + (t e.2:ℤ) - (↑(a e.1-b e.1:ℕ) + t e.1) by ring]

variable [Fintype I] [LinearOrder I] {d : I × I → ℕ} {D : Finset (I × I)} {a : I → ℕ}

theorem minimal (ha : Avoid d D a) :
    ∃ b, Avoid d D b ∧ ∀ t, Avoid d D t → ¬ toLex t < toLex b := by
  let A := {x : Lex (I → ℕ) | Avoid d D (ofLex x)}
  obtain ⟨x,hx,hl⟩ := wellFounded_lt.has_min A ⟨toLex a,ha⟩
  exact ⟨ofLex x,hx,fun t ht => hl (toLex t) ht⟩

omit [Fintype I] in
theorem mix_lt {b t : I → ℕ} (h : toLex t < toLex b) (hb : ∀ i, b i ≤ a i) :
    toLex (mix a b t) < toLex a := by
  obtain ⟨i,hi,hh⟩ := h
  refine ⟨i,fun j hj => ?_,?_⟩
  · change a j - b j + t j = a j
    rw [show t j = b j from hi j hj,Nat.sub_add_cancel (hb j)]
  · change a i - b i + t i < a i
    have ht : t i < b i := hh
    exact (Nat.add_lt_add_left ht _).trans_eq (Nat.sub_add_cancel (hb i))

theorem cheap (ha : Avoid d D a) (hm : ∀ t, Avoid d D t → ¬ toLex t < toLex a) :
    Cheap D a := by
  intro S
  let h (i : I) := if i ∈ S then a i else 0
  let B := ∀ i, Fin (h i+1)
  let f (b : B) (i : I) := (b i).val
  have hh (b : B) (i : I) : f b i ≤ h i := Nat.le_of_lt_succ (b i).isLt
  have hu (b : B) (i : I) : f b i ≤ a i := (hh b i).trans (by unfold h; split <;> omega)
  have hz (b : B) (i : I) (hi : i ∉ S) : f b i = 0 := by
    have hl := hh b i
    unfold h at hl
    rw [ite_eq_right hi] at hl
    exact Nat.eq_zero_of_le_zero hl
  have hc : Fintype.card B = ∏ i ∈ S, (a i+1) := by
    unfold B
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    rw [← prod_subset (subset_univ S) (f := fun i => h i+1) (fun i _ hi => by simp [h,hi])]
    exact prod_congr rfl fun i hi => by simp [h,hi]
  rw [← hc]
  apply triangle (incident D S) (fun b => toLex (f b)) _
    (fun b => left d a (f b)) (fun b => right d (f b))
  · intro b e he eq
    have hs : mix a (f b) (f b) = a := funext fun i => Nat.sub_add_cancel (hu b i)
    have hc := (conflict _ _ _ _ _).mp eq
    rw [hs] at hc
    exact ha e (in_incident.mp he).1 hc
  · intro b t ht
    by_contra! hno
    apply hm (mix a (f b) (f t)) _ (mix_lt ht (hu b))
    intro e he hm'
    by_cases hr : e.1 ∈ S ∨ e.2 ∈ S
    · exact hno e (in_incident.mpr ⟨he,hr⟩) ((conflict _ _ _ _ _).mpr hm')
    · obtain ⟨h₁,h₂⟩ := not_or.mp hr
      have hh (i : I) (hi : i ∉ S) : mix a (f b) (f t) i = a i := by
        simp [mix,hz _ i hi]
      rw [hh _ h₁,hh _ h₂] at hm'
      exact ha e he hm'
  · intro b t he
    have hh := toLex.injective he
    exact funext fun i => Fin.ext (congrFun hh i)

theorem compress (ha : Avoid d D a) :
    ∃ b, Avoid d D b ∧ Cheap D b := by
  obtain ⟨b,hb,hm⟩ := minimal ha
  exact ⟨b,hb,cheap hb hm⟩

end
end Frontier.Compact
