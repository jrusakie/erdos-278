import Frontier.Paths.Schedule

/-! A single divisor per pair of pins represents all passing tests.
Any complete invariant for the response set must refine this one. -/
namespace Frontier.Paths
open Finset Peel Conflict
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c x y : I → ℕ} {S T U V W : Finset I}
variable {E F H K : Edges I} {i j k u v : I} {d e f : ℕ}
variable [Fintype I]

def tests (n : I → ℕ) (E : Edges I) (S : Finset I) (i j : I) :=
  if i ∈ S ∧ j ∈ S ∧ i ≠ j then rounds n E Sᶜ.card Sᶜ i j else ∅

theorem mem_tests :
    d ∈ tests n E S i j ↔ i ∈ S ∧ j ∈ S ∧ ∃ T ⊆ Sᶜ, Segment n E i j T d := by
  rw [tests]
  split
  next hh =>
    rw [schedule le_rfl (fun h => mem_compl.mp h hh.1) (fun h => mem_compl.mp h hh.2.1)
      hh.2.2,and_iff_right hh.1,and_iff_right hh.2.1]
  next hh =>
    simp only [notMem_empty,false_iff]
    rintro ⟨hi,hj,T,_,hp⟩
    exact hh ⟨hi,hj,hp.ends.1⟩

def good (n : I → ℕ) (E : Edges I) (S : Finset I) (a : I → ℕ) (i j : I) :=
  (tests n E S i j).filter fun d => a i ≡ a j [MOD d]

def key (n : I → ℕ) (E : Edges I) (S : Finset I) (a : I → ℕ) (i j : I) :=
  spanOf id (good n E S a i j)

theorem read (hd : d ∈ tests n E S i j) (a : I → ℕ) :
    a i ≡ a j [MOD d] ↔ d ∣ key n E S a i j := by
  constructor
  · intro hm
    exact dvd_lcm (f:=id) (mem_filter.mpr ⟨hd,hm⟩)
  intro he
  have hh : a i ≡ a j [MOD key n E S a i j] :=
    (agree_lcm (n:=id) (s:=good n E S a i j)).mp (fun _ hv => (mem_filter.mp hv).2)
  exact hh.of_dvd he

theorem divisor (a : I → ℕ) : key n E S a i j ∣ (n i).gcd (n j) := by
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨_,_,T,_,hp⟩ := mem_tests.mp (mem_filter.mp hd).1
  exact Nat.dvd_gcd hp.divides.1 hp.divides.2

theorem equal_key : key n E S a = key n E S b ↔ Test n E S a b := by
  constructor
  · intro h i hi j hj T ht d hp
    have hh := mem_tests.mpr ⟨hi,hj,T,ht,hp⟩
    rw [read hh a,read hh b,h]
  intro h
  funext i j
  unfold key
  congr 1
  ext d
  rw [good,good,mem_filter,mem_filter]
  apply and_congr_right
  intro hh
  obtain ⟨hi,hj,T,ht,hp⟩ := mem_tests.mp hh
  exact h i hi j hj T ht d hp

theorem coarsest (hn : ∀ i, 0 < n i) {α : Type*} (code : (I → ℕ) → α) :
    (∀ a b, code a = code b → responses n E S a = responses n E S b) ↔
    (∀ a b, code a = code b → key n E S a = key n E S b) := by
  simp only [equal_key,criterion hn]

theorem exact (hn : ∀ i, 0 < n i) :
    (key n E S a = key n E S b ↔ responses n E S a = responses n E S b) ∧
    (key n E S a = key n E S b ↔ multiplicity n E S a = multiplicity n E S b) :=
  ⟨equal_key.trans (criterion hn),equal_key.trans (distribution hn)⟩

end
end Frontier.Paths
