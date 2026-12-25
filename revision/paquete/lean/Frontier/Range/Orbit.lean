import Frontier.Range.Values

/-! A simultaneous shift by one period gives a free cyclic action
on assignments. This bounds the number of different output values. -/
namespace Frontier.Range
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} {n a b : I → ℕ} {u v : ℕ}

theorem shift (he : ∀ i, a i + u ≡ b i + v [MOD n i]) (s : Finset I) :
    Compact.Nested n s a b := by
  intro i _ j _ h
  have hh := ((he i).symm.of_dvd (Nat.gcd_dvd_left _ (n j))).trans
    ((h.add_right u).trans ((he j).of_dvd (Nat.gcd_dvd_right _ _)))
  exact Nat.ModEq.add_right_cancel' _ hh

variable [Fintype I]

theorem orbit_bound (hn : ∀ i, 0 < n i) :
    (counts n).card * period n ≤ ∏ i, n i := by
  choose f hf using fun k : ↥(counts n) => mem_counts.mp k.property
  let encode : ↥(counts n) × Fin (period n) → ∀ i, Fin (n i) :=
    fun z i => ⟨(f z.1 i + z.2.val) % n i,Nat.mod_lt _ (hn i)⟩
  have hi : Function.Injective encode := by
    rintro ⟨x,s⟩ ⟨y,t⟩ he
    have hh (i) : f x i + s.val ≡ f y i + t.val [MOD n i] :=
      congrArg Fin.val (congrFun he i)
    have h₁ := Compact.monotone hn (shift hh univ)
    have h₂ := Compact.monotone hn (shift (fun i => (hh i).symm) univ)
    rw [hf,hf] at h₁ h₂
    have hxy : x = y := Subtype.ext (le_antisymm h₁ h₂)
    subst y
    have hst : s.val ≡ t.val [MOD period n] :=
      (agree_lcm (s:=univ) (n:=n)).mp (fun i _ => Nat.ModEq.add_left_cancel' _ (hh i))
    rw [show s = t from Fin.ext (hst.eq_of_lt_of_lt s.isLt t.isLt)]
  simpa only [Fintype.card_pi,Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] using
    Fintype.card_le_of_injective encode hi

theorem bit_product (n : I → ℕ) : ∏ i, n i ≤ 2^Scale.bits n := by
  rw [Scale.bits,← prod_pow_eq_pow_sum]
  exact prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    (fun _ _ => (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le)

theorem ceiling (hn : ∀ i, 0 < n i) :
    (Abundant.densities n).card ≤ (densities n).card ∧
    (densities n).card ^ 2 ≤ ∏ i, n i ∧ (∏ i, n i) ≤ 2^Scale.bits n := by
  refine ⟨card_le_card (minimal_sub n),?_,bit_product n⟩
  rw [sq]
  have hc : (densities n).card ≤ (counts n).card := card_image_le
  exact (Nat.mul_le_mul hc (hc.trans (period_bound hn))).trans (orbit_bound hn)

end
end Frontier.Range
