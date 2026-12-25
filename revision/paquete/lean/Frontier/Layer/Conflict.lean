import Frontier.Layer.Triple

/-! A split into m layers, only one of which sees a third row.
Allowing even the *exact* solutions of all layers to be chosen
independently can strictly underestimate the true deficit. -/
namespace Frontier.Layer
open Finset Barrier
variable {p q r m : ℕ}

structure System (p q m : ℕ) : Prop where
  hp : 2 < p
  hpq : p < q
  hm : 1 < m
  h₂ : p ≠ 2*m
  h₃ : q ≠ 2*m
  main : Independent {p,q,2*m}
  active : Independent {p,q,2}

theorem smaller (h : System p q m) : Independent {p,q} := by
  have hh : ({p,q} : Finset ℕ) ⊆ {p,q,2} := by intro i hi; simp at hi ⊢; tauto
  exact ⟨fun _ hi => h.active.large _ (hh hi),
    fun _ hi _ hj => h.active.sep _ (hh hi) _ (hh hj)⟩

def adjust (m : ℕ) (a : ℕ → ℕ) (i : ℕ) := if i=2 then a (2*m) else a i

theorem change (hm : 1 < m) (p q x y z : ℕ) :
    penalty p q (2*m) x y z =
    penalty p q 2 x y z + 2*(m-1)*(if x=y then 1 else 0) := by
  unfold penalty
  split_ifs <;> simp only [mul_zero,mul_one] <;> omega

theorem common (h : System p q m) (a : ℕ → ℕ) :
    (clear row {p,q,2*m} a).card =
      2*(m-1)*(clear row {p,q} a).card + (clear row {p,q,2} (adjust m a)).card := by
  have hp := ne_of_gt h.hp
  have hq := ne_of_gt (h.hp.trans h.hpq)
  have he := equation h.main h.hpq.ne h.h₂ h.h₃ a
  have hh := equation h.active h.hpq.ne hp hq (adjust m a)
  simp only [adjust,ite_eq_right hp,ite_eq_right hq,ite_true] at hh
  have hr : 2*m*baseline p q = 2*baseline p q + 2*(m-1)*baseline p q := by
    rw [← Nat.add_mul, show 2 + 2*(m-1) = 2*m from by have := h.hm; omega]
  rw [hr,change h.hm] at he
  rw [pair_formula (smaller h) h.hpq,Nat.mul_add]
  omega

def independent_cost (p q m : ℕ) := 2*(m-1)*baseline p q + value p q 2

theorem exact (h : System p q m) :
    MinimumHoles row {p,q} (baseline p q) ∧ MinimumHoles row {p,q,2} (value p q 2) ∧
    MinimumHoles row {p,q,2*m} (independent_cost p q m + (min p (2*m) - 2)) := by
  have ht := triple h.active h.hpq (ne_of_gt h.hp) (ne_of_gt (h.hp.trans h.hpq))
  have hs := triple h.main h.hpq h.h₂ h.h₃
  refine ⟨pair (smaller h) h.hpq,ht.1,?_⟩
  have he : value p q (2*m) = independent_cost p q m + (min p (2*m) - 2) := by
    have := ht.2
    have := h.hp
    have := h.hm
    have hr : 2*m*baseline p q = 2*baseline p q + 2*(m-1)*baseline p q := by
      rw [← Nat.add_mul, show 2 + 2*(m-1) = 2*m from by omega]
    unfold independent_cost value
    rw [hr]
    omega
  rw [← he]
  exact hs.1

end Frontier.Layer
