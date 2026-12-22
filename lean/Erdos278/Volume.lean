import Erdos278.Incidence

/-!
# Inclusion-exclusion with prescribed volumes

Once a subfamily has a common point, its volume depends on its supports alone.
-/

noncomputable section
open scoped Classical
open Finset
namespace Erdos278
variable {I J : Type*} {D : J → Type*}
local notation "Ω" => Word D

def used (S : I → Finset J) (T : Finset I) (j : J) : Prop :=
  ∃ i ∈ T, j ∈ S i

variable [Fintype J]

def volume (S : I → Finset J) (d : J → ℕ) (T : Finset I) : ℕ :=
  ∏ j, if used S T j then 1 else d j

def contribution (S : I → Finset J) (d : J → ℕ) (T : Finset I) : ℤ :=
  (-1 : ℤ) ^ (T.card + 1) * (volume S d T : ℤ)

variable [∀ j, Fintype (D j)]
local notation "d₀" => (fun j => Fintype.card (D j))

def points (S : I → Finset J) (a : I → Ω) (i : I) : Finset (Ω) :=
  (cylinder (S i) (a i)).toFinset

@[simp] theorem mem_points {S : I → Finset J} {a : I → Ω} {i : I} {x : Ω} :
    x ∈ points S a i ↔ x ∈ cylinder (S i) (a i) := Set.mem_toFinset

theorem volume_of_meets {S : I → Finset J} {a : I → Ω} {T : Finset I}
    (hT : T.Nonempty) (h : meets S a T) :
    (T.inf' hT (points S a)).card = volume S d₀ T := by
  obtain ⟨x, hx⟩ := h
  let G (j : J) : Finset (D j) := if used S T j then {x j} else univ
  have he : T.inf' hT (points S a) = Fintype.piFinset G := by
    ext z
    rw [mem_inf', Fintype.mem_piFinset]
    constructor
    · intro hz j
      by_cases hj : used S T j
      · obtain ⟨i, hi, hji⟩ := hj
        have hji' : used S T j := ⟨i, hi, hji⟩
        simp only [G, ite_eq_left hji', mem_singleton]
        exact ((mem_points.mp (hz i hi)) j hji).trans ((hx i hi) j hji).symm
      · simp [G, hj]
    · intro hz i hi
      apply mem_points.mpr
      intro j hj
      have hu : used S T j := ⟨i, hi, hj⟩
      have hzj := hz j
      simp only [G, ite_eq_left hu, mem_singleton] at hzj
      exact hzj.trans ((hx i hi) j hj)
  rw [he, Fintype.card_piFinset]
  apply prod_congr rfl
  intro j _
  by_cases hu : used S T j <;> simp [G, hu]

theorem empty_of_not_meets {S : I → Finset J} {a : I → Ω} {T : Finset I}
    (hT : T.Nonempty) (h : ¬meets S a T) :
    T.inf' hT (points S a) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  exact h ⟨x, fun i hi => mem_points.mp ((mem_inf' hT).mp hx i hi)⟩

variable [Fintype I]

def nonemptyParts (I : Type*) [Fintype I] : Finset (Finset I) :=
  (univ : Finset I).powerset.filter Finset.Nonempty

theorem covered_card (S : I → Finset J) (a : I → Ω) :
    ((covered S a).ncard : ℤ) =
      ∑ T ∈ nonemptyParts I, if meets S a T then contribution S d₀ T else 0 := by
  have he : (covered S a).toFinset = univ.biUnion (points S a) := by
    ext z
    rw [Set.mem_toFinset, mem_biUnion]
    simp [covered]
  rw [Set.ncard_eq_toFinset_card', he, inclusion_exclusion_card_biUnion,
      ← sum_coe_sort (nonemptyParts I)]
  apply sum_congr rfl
  intro T _
  have hT : T.val.Nonempty := (mem_filter.mp T.property).2
  by_cases h : meets S a T.val
  · rw [ite_eq_left h, volume_of_meets hT h]
    rfl
  · rw [ite_eq_right h, empty_of_not_meets hT h, card_empty, Nat.cast_zero, mul_zero]

end Erdos278
