import Frontier.Paths.Key
import Frontier.Bags.Sound

/-! A cheaper sufficient test. Per-row periods need only contain
the moduli queried by incident edges, even if the original periods
have much larger powers. -/
namespace Frontier.Paths
open Finset Peel Conflict
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c x y : I → ℕ} {S T U V W : Finset I}
variable {E F H K : Edges I} {i j k u v : I} {d e f : ℕ}

def Covers (n : I → ℕ) (E : Edges I) (q : I → ℕ) :=
  ∀ i j, Arc E i j → Sieve.edge n i j ∣ q i

theorem Segment.ends_dvd {q : I → ℕ} (hp : Segment n E i j T d)
    (hq : Covers n E q) : d ∣ q i ∧ d ∣ q j := by
  induction hp with
  | one ha _ =>
    refine ⟨hq _ _ ha,?_⟩
    rw [Sieve.edge,Nat.gcd_comm]
    exact hq _ _ ha.symm
  | cons ha _ _ _ _ ih =>
    exact ⟨(Nat.gcd_dvd_left _ _).trans (hq _ _ ha),(Nat.gcd_dvd_right _ _).trans ih.2⟩

variable [Fintype I]

def periodAt (n : I → ℕ) (E : Edges I) (i : I) :=
  spanOf (Sieve.edge n i) (univ.filter fun j => Arc E i j)

theorem covered (n : I → ℕ) (E : Edges I) : Covers n E (periodAt n E) :=
  fun i j he => dvd_lcm (f:=Sieve.edge n i) (mem_filter.mpr ⟨mem_univ j,he⟩)

theorem least {q : I → ℕ} (hq : Covers n E q) (i : I) : periodAt n E i ∣ q i :=
  Finset.lcm_dvd fun _ hj => hq i _ (mem_filter.mp hj).2

theorem shrunk (n : I → ℕ) (E : Edges I) (i : I) : periodAt n E i ∣ n i :=
  least (n:=n) (E:=E) (fun _ _ _ => Nat.gcd_dvd_left _ _) i

theorem controls {q : I → ℕ} (hq : Covers n E q) (hh : Orbit.Same q S a b) :
    Test n E S a b := by
  intro i hi j hj T _ d hp
  obtain ⟨h₁,h₂⟩ := hp.ends_dvd hq
  exact hh _ hi _ hj d h₁ h₂

theorem projection (h : Orbit.Same (periodAt n E) S a b) :
    key n E S a = key n E S b := equal_key.mpr (controls (covered _ _) h)

theorem key_dvd (n : I → ℕ) (E : Edges I) (S : Finset I) (a : I → ℕ) (i j : I) :
    key n E S a i j ∣ (periodAt n E i).gcd (periodAt n E j) := by
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨_,_,T,_,hp⟩ := mem_tests.mp (mem_filter.mp hd).1
  obtain ⟨hl,hr⟩ := hp.ends_dvd (covered _ _)
  exact Nat.dvd_gcd hl hr

theorem mask_equal {q : I → ℕ} (hq : Covers n E q) (h : Orbit.Same q univ a b) :
    outcome n E a = outcome n E b := by
  ext ⟨i,j⟩
  rw [mem_outcome,mem_outcome,mem_graph,mem_graph]
  refine and_congr_right fun he => h _ (mem_univ i) _ (mem_univ j) _ (hq i j (Or.inl he)) ?_
  rw [Nat.gcd_comm]
  exact hq j i (Or.inr he)

end
end Frontier.Paths
