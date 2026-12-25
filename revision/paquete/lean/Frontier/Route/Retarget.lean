import Frontier.Route.Complete

/-! Any first addition from a real graph is safe. The enlarged graph may
be unrealizable, but the terms involving the pair have a real model. -/
namespace Frontier.Route
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} {n a : I → ℕ} {i j : I}

def addPair (F : Mask I) (i j : I) : Mask I :=
  fun x y => F x y ∨ x=i ∧ y=j ∨ x=j ∧ y=i

def localSet [Fintype I] (F : Mask I) (i j : I) :=
  univ.filter fun k => k=j ∨ F i k ∧ F j k

theorem near [Fintype I] {F : Mask I} {k : I} :
    k ∈ localSet F i j ↔ k=j ∨ F i k ∧ F j k := by simp [localSet]

theorem outside (h : ¬ graph n a i j) : i ≠ j := by
  rintro rfl
  exact h (Nat.ModEq.refl _)

variable [Fintype I]

theorem excludes (h : ¬ graph n a i j) : i ∉ localSet (graph n a) i j := by
  intro hi
  rcases near.mp hi with he|he
  · exact outside h he
  · exact h ((symmetric _ _ _ _).mpr he.2)

theorem retarget (hn : ∀ i, 0 < n i) (a : I → ℕ) (i j : I) :
    ∃ x, ∀ k ∈ localSet (graph n a) i j, x ≡ a k [MOD (n i).gcd (n k)] := by
  let m := fun k => (n i).gcd (n k)
  apply Compact.simultaneous (n := m) (fun _ => Nat.gcd_pos_of_pos_left _ (hn _))
  intro k hk l hl
  have ha : (m k).gcd (m l) ∣ (n k).gcd (n l) :=
    Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
      ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
  rcases near.mp hk with rfl|hk'
  · rcases near.mp hl with rfl|hl'
    · exact Nat.ModEq.refl _
    · exact Nat.ModEq.of_dvd ha hl'.2
  rcases near.mp hl with rfl|hl'
  · exact Nat.ModEq.of_dvd ha ((symmetric _ _ _ _).mpr hk'.2)
  exact ((Nat.ModEq.symm hk'.1).of_dvd (Nat.gcd_dvd_left _ _)).trans
    (Nat.ModEq.of_dvd (Nat.gcd_dvd_right _ _) hl'.1)

theorem model (hn : ∀ i, 0 < n i) (h : ¬ graph n a i j) :
    ∃ b, ∀ k ∈ insert i (localSet (graph n a) i j), ∀ l ∈ insert i (localSet (graph n a) i j),
      addPair (graph n a) i j k l ↔ graph n b k l := by
  obtain ⟨x,hx⟩ := retarget hn a i j
  let b (k) := if k = i then x else a k
  have hl (k) (hk : k ∈ localSet (graph n a) i j) : k ≠ i := by
    rintro rfl
    exact excludes h hk
  have hi (k) (hk : k ∈ localSet (graph n a) i j) :
      addPair (graph n a) i j i k ∧ graph n b i k := by
    constructor
    · rcases near.mp hk with rfl|hh
      · exact .inr (.inl ⟨rfl,rfl⟩)
      · exact .inl hh.1
    · unfold graph
      simp only [b,ite_eq_right (hl k hk),ite_true]
      exact hx _ hk
  refine ⟨b,?_⟩
  intro k hk l hl'
  rcases mem_insert.mp hk with rfl|hk
  · rcases mem_insert.mp hl' with rfl|hl'
    · exact iff_of_true (.inl (Nat.ModEq.refl _)) (Nat.ModEq.refl _)
    · exact iff_of_true (hi _ hl').1 (hi _ hl').2
  rcases mem_insert.mp hl' with rfl|hl'
  · refine iff_of_true ?_ ((symmetric _ _ _ _).mp (hi _ hk).2)
    rcases near.mp hk with rfl|hh
    · exact .inr (.inr ⟨rfl,rfl⟩)
    · exact .inl ((symmetric _ _ _ _).mp hh.1)
  simp [addPair,graph,b,hl k hk,hl l hl']

end
end Frontier.Route
