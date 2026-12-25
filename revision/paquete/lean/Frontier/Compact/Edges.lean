import Frontier.Compact.Box
import Frontier.Compact.Constraints

/-! A short representative of each feasible set of separations. -/
namespace Frontier.Compact
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [LinearOrder I]

def common (n : I → ℕ) (e : I × I) := (n e.1).gcd (n e.2)
def cap (n : I → ℕ) (s : Finset I) (i : I) := (n i).gcd (spanOf n (s.erase i))

def pairs (n : I → ℕ) (s : Finset I) :=
  (s ×ˢ s).filter fun e => e.1 < e.2 ∧ 1 < common n e

def apart (n : I → ℕ) (s : Finset I) (a : I → ℕ) :=
  (pairs n s).filter fun e => ¬ a e.1 ≡ a e.2 [MOD common n e]

variable {n : I → ℕ} {a b : I → ℕ} {s : Finset I} {i j : I}

theorem cap_dvd (hj : j ∈ s) (h : i ≠ j) (n : I → ℕ) :
    (n i).gcd (n j) ∣ cap n s i :=
  Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans
    (dvd_lcm (mem_erase.mpr ⟨h.symm,hj⟩)))

theorem rounded_avoid (h : Avoid (common n) (apart n s a) b) :
    Avoid (common n) (apart n s a) (fun i => b i % cap n s i) := by
  intro e he
  obtain ⟨hh,_⟩ := mem_filter.mp he
  obtain ⟨hm,hl,_⟩ := mem_filter.mp hh
  obtain ⟨hi,hj⟩ := mem_product.mp hm
  have hd : common n e ∣ cap n s e.2 := by
    rw [common,Nat.gcd_comm]
    exact cap_dvd hi hl.ne.symm _
  intro hm
  exact h e he (((Nat.mod_modEq _ _).symm.of_dvd (cap_dvd hj hl.ne n)).trans
    (hm.trans ((Nat.mod_modEq _ _).of_dvd hd)))

theorem is_nested (hn : ∀ i, 0 < n i) (h : Avoid (common n) (apart n s a) b) :
    Nested n s b a := by
  have hh (i : I) (hi : i ∈ s) (j : I) (hj : j ∈ s) (hl : i < j)
      (he : b i ≡ b j [MOD (n i).gcd (n j)]) : a i ≡ a j [MOD (n i).gcd (n j)] := by
    by_contra ht
    have hg : 1 < (n i).gcd (n j) := by
      have hh := Nat.gcd_pos_of_pos_left (n j) (hn i)
      have hd : (n i).gcd (n j) ≠ 1 := fun hm => ht (by rw [hm]; exact Nat.modEq_one)
      omega
    exact h (i,j) (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,hl,hg⟩,ht⟩) he
  intro i hi j hj he
  rcases lt_trichotomy i j with hl|rfl|hl
  · exact hh _ hi _ hj hl he
  · exact Nat.ModEq.refl _
  · rw [Nat.gcd_comm] at he ⊢
    exact (hh _ hj _ hi hl he.symm).symm

theorem shrink (hn : ∀ i, 0 < n i) [Fintype I] (s : Finset I) (a : I → ℕ) :
    ∃ b, Nested n s b a ∧ (∀ i, b i < cap n s i) ∧ Cheap (apart n s a) b ∧
      Cheap (pairs n s) b := by
  have hr : Avoid (common n) (apart n s a) a := fun _ h => (mem_filter.mp h).2
  obtain ⟨b,hb,hc⟩ := compress hr
  let c (i : I) := b i % cap n s i
  have hl : Cheap (apart n s a) c := by
    intro S
    apply le_trans _ (hc S)
    exact prod_le_prod fun i _ => Nat.add_le_add_right (Nat.mod_le _ _) _
  refine ⟨c,is_nested hn (rounded_avoid hb),fun i =>
    Nat.mod_lt _ (Nat.gcd_pos_of_pos_left _ (hn i)),hl,fun S => ?_⟩
  apply (hl S).trans
  apply Nat.pow_le_pow_right (by decide)
  exact card_le_card fun e he =>
    in_incident.mpr ⟨(mem_filter.mp (in_incident.mp he).1).1,(in_incident.mp he).2⟩

end
end Frontier.Compact
