import Frontier.Prescribe.Edges

/-! On this construction, equality of all shared-residue tests is
exactly equality of the meeting graph. -/
namespace Frontier.Prescribe
open Finset Orbit Menu
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [LinearOrder I]
variable {q : I × I → ℕ} {n p : I → ℕ} {i j : I} {x y : Vector}

def arcs (I : Type) [Fintype I] [LinearOrder I] :=
  ((univ : Finset I) ×ˢ univ).filter fun e => e.1 < e.2

def graph (n p : I → ℕ) (x : Vector) :=
  (arcs I).filter fun e => x (added n p e.1) ≡ x (added n p e.2) [MOD (n e.1).gcd (n e.2)]

def mark (n p : I → ℕ) (x : Vector) :=
  profile Family.size (rows n p) (spanOf n univ) x

omit [LinearOrder I] in
theorem member (i : I) (n p : I → ℕ) : added n p i ∈ rows n p :=
  mem_image_of_mem _ (mem_univ i)

omit [LinearOrder I] in
theorem at_row (ht : Tags n p) (i : I) : lowSize Family.size (spanOf n univ) (added n p i) = n i := by
  rw [lowSize,ht.big,ht.low]

theorem test (h : i < j) (n p : I → ℕ) (x : Vector) :
    (i,j) ∈ graph n p x ↔ x (added n p i) ≡ x (added n p j) [MOD (n i).gcd (n j)] := by
  simp [graph,arcs,h]

theorem detect (ht : Tags n p) (he : Equivalent (spanOf n univ) (mark n p x) (mark n p y)) :
    graph n p x = graph n p y := by
  have hh := (match_iff ht.separate).mp he
  refine filter_congr fun e _ => ?_
  exact hh _ (member e.1 n p) _ (member e.2 n p) _ (by rw [at_row ht]; exact Nat.gcd_dvd_left _ _)
    (by rw [at_row ht]; exact Nat.gcd_dvd_right _ _)

theorem cls (he : graph n p x = graph n p y) (i j : I) :
    x (added n p i) ≡ x (added n p j) [MOD (n i).gcd (n j)] ↔
      y (added n p i) ≡ y (added n p j) [MOD (n i).gcd (n j)] := by
  rcases lt_trichotomy i j with hl|rfl|hl
  · rw [← test hl,he,test hl]
  · exact iff_of_true (Nat.ModEq.refl _) (Nat.ModEq.refl _)
  have hh := (test hl n p x).symm.trans ((Finset.ext_iff.mp he (j,i)).trans (test hl n p y))
  rw [Nat.gcd_comm]
  exact ⟨fun h => (hh.mp h.symm).symm,fun h => (hh.mpr h.symm).symm⟩

theorem classify (ht : Tags n p) (hp : ∀ i j, i < j → ((n i).gcd (n j)).Prime)
    (he : graph n p x = graph n p y) :
    Equivalent (spanOf n univ) (mark n p x) (mark n p y) := by
  apply (match_iff ht.separate).mpr
  intro u hu v hv e hu' hv'
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  obtain ⟨j,_,rfl⟩ := mem_image.mp hv
  rw [at_row ht] at hu' hv'
  by_cases hij : i = j
  · subst i
    exact iff_of_true (Nat.ModEq.refl _) (Nat.ModEq.refl _)
  have hh : ((n i).gcd (n j)).Prime := by
    rcases lt_or_gt_of_ne hij with h|h
    · exact hp i j h
    rw [Nat.gcd_comm]
    exact hp j i h
  rcases (Nat.dvd_prime hh).mp (Nat.dvd_gcd hu' hv') with rfl|rfl
  · exact iff_of_true Nat.modEq_one Nat.modEq_one
  exact cls he i j

theorem all_graphs (ht : Tags n p) (G : Finset (I × I)) (hg : G ⊆ arcs I)
    (a : I → ℤ) (ha : Shows n (fun i j => (i,j) ∈ G) a) : ∃ x, graph n p x = G := by
  let z := Frontier.reduce n a
  let r (x) := if he : ∃ i, added n p i = x then z he.choose else 0
  have hr (i : I) : r (added n p i) = z i := by
    have hh : ∃ j, added n p j = added n p i := ⟨i,rfl⟩
    unfold r
    rw [dite_eq_left hh,ht.injective hh.choose_spec]
  refine ⟨r,?_⟩
  ext ⟨i,j⟩
  by_cases h : i < j
  · rw [test h,hr,hr]
    exact (reduced_iff ht.pos a i j (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)).trans
      (ha i j h).symm
  exact iff_of_false (fun he => h (mem_filter.mp (mem_filter.mp he).1).2)
    (fun he => h (mem_filter.mp (hg he)).2)

end
end Frontier.Prescribe
