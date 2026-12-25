import Frontier.Abundant.Letters

/-! Reduction modulo the private factor of a long row discards
all low words but its own. -/
namespace Frontier.Abundant
open Finset Orbit Anchor
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
variable {H : Finset I} {D : Finset ℕ} {M : ℕ}
structure Injection (s H : Finset I) (d : ℕ) (a b : I → ℕ) : Prop where
  fixed : ∀ i ∈ s \ H, b i = a i
  small : ∀ i ∈ H, b i < d
  distinct : Set.InjOn b (↑H : Set I)

theorem residue (hp : Private n s d) (h : Shape n s d D H) (hi : i ∈ H)
    (b : I → ℕ) (ht : b i < d) :
    (clear n s b).card ≡ profile n s d b (b i) [MOD rest n d i] := by
  rw [clear_size,profile_total hp.dpos,← add_sum_erase _ _ (mem_range.mpr ht)]
  have he : rest n d i ∣ ∑ x ∈ (range d).erase (b i), profile n s d b x := by
    refine Finset.dvd_sum fun x hx => ?_
    have h₁ := (mem_erase.mp hx).1
    have h₂ := mem_range.mp (mem_erase.mp hx).2
    have hm : ¬ x ≡ b i [MOD (n i).gcd d] := by
      change ¬ x ≡ b i [MOD Anchor.low n d i]
      rw [h.full _ hi]
      exact fun he => h₁ (he.eq_of_lt_of_lt h₂ ht)
    rw [factors hp b h₂,← mul_prod_erase s _ (h.subset hi),ite_eq_right hm]
    exact dvd_mul_right _ _
  simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr he).add_left (profile n s d b (b i))

def factor (r : I → ℕ) (H : Finset I) (i : I) := (r i-1) * plain r (H.erase i)

theorem isolate (hp : Private n s d) (h : Shape n s d D H) (ha : Full n (s \ H) d D a)
    (hb : Injection s H d a b) (hi : i ∈ H) :
    (clear n s b).card ≡ factor (rest n d) H i * profile n (s \ H) d a (b i) [MOD rest n d i] := by
  have ht := hb.small i hi
  refine (residue hp h hi b ht).trans ?_
  apply congrArg (· % rest n d i)
  rw [factors hp b ht,← prod_sdiff h.subset,factors (short_private hp h ha) a ht,mul_comm]
  congr 1
  · rw [← mul_prod_erase H _ hi,ite_eq_left Nat.ModEq.rfl,factor]
    refine congrArg (_ * ·) (prod_congr rfl fun j hj => ?_)
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    refine ite_eq_right ?_
    change ¬ b i ≡ b j [MOD Anchor.low n d j]
    rw [h.full _ hj']
    exact fun hm => hne (hb.distinct hj' hi (hm.eq_of_lt_of_lt ht (hb.small _ hj')).symm)
  exact prod_congr rfl fun j hj => by rw [hb.fixed j hj]

end
end Frontier.Abundant
