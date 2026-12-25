import Frontier.Prescribe.Decorate
import Frontier.Examples.Certified

/-! Any maximizing family in the sense of the original density
question minimizes the physical hole count. -/
namespace Frontier.Prescribe
open Finset Orbit Menu
open scoped Classical
noncomputable section
open CongruenceCovering Erdos278 Filter

variable {A : Finset ℕ} {I : Type*} {n : I → ℕ}

def den (A : Finset ℕ) (b : ↥A → ℤ) :=
  HasNatDensity {x : ℕ | Covered (fun i : ↥A => i.val) b x} (erdos_278.parts.i.answer A)

def nat (A : Finset ℕ) (b : ↥A → ℤ) (x : ℕ) :=
  if hx : x ∈ A then Frontier.reduce (fun i : ↥A => i.val) b ⟨x,hx⟩ else 0

theorem count_eq (hs : ∀ i ∈ A, 0 < i) (a : Vector) :
    profile (fun i : ↥A => i.val) univ 1 (fun i => a i.val) 0 =
      (clear Family.size A a).card := by
  refine Parity.cardinal (S := A) (L := spanOf Family.size A) ?_ (G := clear Family.size A) ?_ a
  · have hh (i) (hi : i ∈ A) : Family.size i = id i := max_eq_right (hs i hi)
    refine Nat.dvd_antisymm (lcm_dvd ?_) (lcm_dvd ?_)
    · intro i hi
      rw [← hh i hi]
      exact dvd_lcm hi
    intro i hi
    rw [hh i hi]
    exact dvd_lcm hi
  intro b x
  rw [mem_clear]
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi =>
    by rw [show Family.size i = id i from max_eq_right (hs _ hi)]

theorem optimal (hs : ∀ i ∈ A, 0 < i) (b : ↥A → ℤ) : den A b ↔ Best A (nat A b) := by
  let m := fun i : ↥A => i.val
  have hn : ∀ i, 0 < m i := fun i => hs _ i.property
  have hm : (fun i : ↥A => nat A b i.val) = Frontier.reduce m b :=
    funext fun i => dite_eq_left i.property
  have hc := count_eq hs (nat A b)
  rw [hm] at hc
  have hb := tally_complement (reduce_iff hn b)
  rw [hc] at hb
  have he (c : Vector) : count m (fun i => (c i.val : ℤ)) + (clear Family.size A c).card = period m := by
    have hh := lift_complement m (fun i => c i.val)
    rw [count_eq hs] at hh
    exact hh
  have hp : (0 : ℝ) < period m := Nat.cast_pos.mpr (span_pos hn _)
  have hg := erdos_278.parts.i A hs
  have hl := limits hn b
  constructor
  · intro h c
    have hh := hg.2 (show dens m (fun i => (c i.val : ℤ)) ∈ _ from ⟨_,limits hn _⟩)
    rw [← tendsto_nhds_unique hl h] at hh
    have hj : count m (fun i => (c i.val : ℤ)) ≤ count m b :=
      Nat.cast_le.mp ((div_le_div_iff_of_pos_right hp).mp hh)
    have := he c
    omega
  intro h
  have hu := h (nat A (residues A))
  have hr := tally_complement (reduce_iff hn (residues A))
  have hv := count_eq hs (nat A (residues A))
  have hm' : (fun i : ↥A => nat A (residues A) i.val) = Frontier.reduce m (residues A) :=
    funext fun i => dite_eq_left i.property
  rw [hm'] at hv
  rw [hv] at hr
  have hh : dens m (residues A) ≤ dens m b :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hp.le
  rw [tendsto_nhds_unique (limits hn _) (erdos_278_witness _ hs)] at hh
  have he' : erdos_278.parts.i.answer A = dens m b := le_antisymm hh (hg.2 ⟨b,hl⟩)
  rw [den,he']
  exact hl

theorem reduced_iff (hn : ∀ i, 0 < n i) (a : I → ℤ) (i j : I) {e : ℕ}
    (hi : e ∣ n i) (hj : e ∣ n j) :
    (Frontier.reduce n a i ≡ Frontier.reduce n a j [MOD e]) ↔ (a i ≡ a j [ZMOD e]) := by
  have he (k : I) (hk : e ∣ n k) : (Frontier.reduce n a k : ℤ) ≡ a k [ZMOD e] := by
    rw [Frontier.reduce,Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (hn k).ne'))]
    apply Int.ModEq.of_dvd (show (e : ℤ) ∣ n k by exact_mod_cast hk)
    simp only [Int.ModEq,Int.emod_emod]
  rw [← Int.natCast_modEq_iff]
  exact ⟨fun h => (he i hi).symm.trans (h.trans (he j hj)),
    fun h => (he i hi).trans (h.trans (he j hj).symm)⟩

end
end Frontier.Prescribe
