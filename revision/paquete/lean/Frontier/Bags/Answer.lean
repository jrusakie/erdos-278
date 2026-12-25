import Frontier.Bags.Count
import Frontier.Maximum

/-! A total answer in the source type. The default elimination
order is increasing. The correctness proof allows every order. -/
namespace Erdos278
open Frontier Finset CongruenceCovering
open scoped Classical
noncomputable section

def bag_plan (A : Finset ℕ) :=
  Bags.plan (fun i : ↥A => i.val) ((univ : Finset ↥A).sort (· ≤ ·))

def bag_value (A : Finset ℕ) := Bags.density (fun i : ↥A => i.val) (bag_plan A)

def bag_residues (A : Finset ℕ) := fun i : ↥A =>
  (Bags.output (fun j : ↥A => j.val) (bag_plan A) i : ℤ)

theorem bag_ready (A : Finset ℕ) :
    Bags.Ready (fun i : ↥A => i.val) (bag_plan A) :=
  (Bags.ready _ (sort_nodup _ _) (by ext; simp)).1

theorem bag_maximum (A : Finset ℕ) (hA : ∀ p ∈ A, 0 < p) :
    IsGreatest {δ : ℝ | ∃ a : ↥A → ℤ,
      HasNatDensity {x : ℕ | Covered (fun i : ↥A => i.val) a x} δ} (bag_value A) :=
  Bags.greatest (n:=fun i : ↥A => i.val) (fun i => hA i.val i.property) (bag_ready A)

theorem bag_witness (A : Finset ℕ) (hA : ∀ p ∈ A, 0 < p) :
    (∀ i : ↥A, 0 ≤ bag_residues A i ∧ bag_residues A i < i.val) ∧
    HasNatDensity {x : ℕ | Covered (fun i : ↥A => i.val) (bag_residues A) x}
      (bag_value A) := by
  obtain ⟨hl,ha⟩ := Bags.witness (n:=fun i : ↥A => i.val) (fun i => hA i.val i.property)
    (bag_ready A)
  exact ⟨fun i => ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (hl i)⟩,ha⟩

theorem bag_bound (A : Finset ℕ) :
    let T := bag_plan A
    Bags.nodes T = 2*A.card+1 ∧
    Bags.work (fun i : ↥A => i.val) T ≤ Bags.budget A.card (Bags.width T) := by
  let n := fun i : ↥A => i.val
  let l := (univ : Finset ↥A).sort (· ≤ ·)
  have hl : l.Nodup := sort_nodup _ _
  obtain ⟨_,hw,hc⟩ := Bags.ready n hl (by ext; simp [l])
  have he := Bags.entries n hl (by ext; simp [l])
  rw [← hw,Fintype.card_coe] at he
  rw [Fintype.card_coe] at hc
  exact ⟨hc,he⟩

theorem bag_agrees (A : Finset ℕ) (hA : ∀ p ∈ A, 0 < p) :
    bag_value A = erdos_278.parts.i.answer A :=
  (bag_maximum _ hA).unique (erdos_278.parts.i _ hA)

end
end Erdos278
