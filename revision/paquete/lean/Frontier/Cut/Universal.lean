import Frontier.Cut.Probe

/-! Universal validity of scalar multiplication at a divisor d.
Even testing only single rows larger than the prefix period suffices. -/
namespace Frontier.Cut
open Finset
open scoped Classical
noncomputable section

def ScalarFor (s : Finset ℕ) (d A : ℕ) :=
  ∀ t : Finset ℕ, (∀ i ∈ t, 0 < i) → Disjoint s t →
    (spanOf Family.size s).gcd (spanOf Family.size t) = d →
    ∀ B, MinimumHoles (rest Family.size d) t B →
      MinimumHoles Family.size (s ∪ t) (A * B)

def SingleFor (s : Finset ℕ) (d A : ℕ) :=
  ∀ i > spanOf Family.size s, (spanOf Family.size s).gcd i = d →
    MinimumHoles Family.size (s ∪ {i}) (A * (i / d - 1))

variable {s : Finset ℕ} {d A : ℕ}

theorem fresh (hi : spanOf Family.size s < A) : A ∉ s := by
  intro h
  have hh : Family.size A ∣ spanOf Family.size s := dvd_lcm h
  exact hi.not_ge ((le_max_right _ _).trans (Nat.le_of_dvd (span_pos Family.positive _) hh))

theorem restrict (h : ScalarFor s d A) : SingleFor s d A := by
  intro i hi hg
  have hp := (span_pos Family.positive _).trans hi
  have he : Family.size i = i := max_eq_right hp
  have hh : Disjoint s {i} := by simp [fresh hi]
  have hd : d ∣ i := hg ▸ Nat.gcd_dvd_right _ _
  have hm := singleton_min (positive Family.positive d) i
  have hl : rest Family.size d i = i / d := by rw [rest,he,Nat.gcd_eq_right hd]
  rw [hl] at hm
  exact h {i} (by simpa using hp) hh (by rwa [span_one,he]) _ hm

theorem single_forces (hd : d ∣ spanOf Family.size s) (ha : MinimumHoles Family.size s A)
    (h : SingleFor s d A) : Together Family.size s d A := by
  let p := spanOf Family.size s
  let i := d * (p+1)
  have hp : 0 < p := span_pos Family.positive _
  have hd' := Nat.pos_of_dvd_of_pos hd hp
  have hi : p < i := (Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_left _ hd')
  have hg : p.gcd i = d := probe_gcd hd
  have he : Family.size i = i := max_eq_right (hp.trans hi)
  have hb : rest Family.size d i = p+1 := by
    rw [rest,he,Nat.gcd_eq_right (show d ∣ i from Nat.dvd_mul_right _ _)]
    exact Nat.mul_div_cancel_left _ hd'
  have hm := singleton_min (positive Family.positive d) i
  rw [hb,Nat.add_sub_cancel] at hm
  have hh := h i hi hg
  rw [show i/d=p+1 from Nat.mul_div_cancel_left _ hd',Nat.add_sub_cancel] at hh
  exact (product_iff Family.positive (by simp [fresh hi]) (by rwa [span_one,he]) ha hm hp).mp hh

theorem universal_iff (hd : d ∣ spanOf Family.size s) (ha : MinimumHoles Family.size s A) :
    ScalarFor s d A ↔ Together Family.size s d A :=
  ⟨fun h => single_forces hd ha (restrict h),
   fun h _ _ hst hg _ hm => product Family.positive hst hg ha hm h⟩

end
end Frontier.Cut
