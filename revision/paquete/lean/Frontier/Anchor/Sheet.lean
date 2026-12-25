import Frontier.Anchor.Gain
import Frontier.Concentration

/-! Split the low product by the distinguished digit q. Restoring
the removed row buys exactly one conditional gain on active slices. -/
namespace Frontier.Anchor
open Finset Orbit
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
variable {u c : ℕ}

theorem split (hp : Private n s d) (h : Block n s d q A)
    (hi : q ∣ low n d i) (hu : u < q)
    (hb : b i ≡ pack d q u c [MOD low n d i]) {y : ℕ} (hy : y < q) (z : ℕ) :
    pack d q y z ≡ b i [MOD low n d i] ↔ y = u ∧ z ≡ c [MOD low n d i / q] := by
  have he : low n d i ∣ d := Nat.gcd_dvd_right _ _
  refine (Iff.trans (show _ ↔ pack d q y z ≡ pack d q u c [MOD low n d i] from
    ⟨fun hm => hm.trans hb,fun hm => hm.trans hb.symm⟩) ?_)
  rw [pack_iff hp.dpos h.divides he, Nat.gcd_eq_right hi]
  exact and_congr ⟨fun hm => hm.eq_of_lt_of_lt hy hu,fun ht => ht ▸ Nat.ModEq.rfl⟩ Iff.rfl

theorem point (hp : Private n s d) (h : Block n s d q A)
    (hs : i ∈ s) (hi : q ∣ low n d i) (hu : u < q)
    (hb : b i ≡ pack d q u c [MOD low n d i])
    (ha : ∀ k ∈ s.erase i, b k = a k) {y : ℕ} (hy : y < q) (z : ℕ) :
    profile n s d b (pack d q y z) +
      (if y = u ∧ z ≡ c [MOD low n d i / q] then gain n s d q a i z y else 0) =
      rest n d i * gain n s d q a i z y := by
  have ht : pack d q y z < d := Nat.mod_lt _ hp.dpos
  have hm : profile n s d b (pack d q y z) =
      letter n d b (pack d q y z) i * gain n s d q a i z y := by
    rw [factors hp b ht,← mul_prod_erase s _ hs]
    refine congrArg (_ * ·) (prod_congr rfl fun k hk => ?_)
    rw [ha k hk]
    rfl
  simp only [hm,letter,split hp h hi hu hb hy z]
  split
  · rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (hp.large i hs).le]
  simp

def rebate (n : I → ℕ) (s : Finset I) (d q : ℕ) (a : I → ℕ) (i : I) (c u z : ℕ) :=
  if z ≡ c [MOD low n d i / q] then gain n s d q a i z u else 0

theorem sheet (hp : Private n s d) (h : Block n s d q A)
    (hs : i ∈ s) (hi : q ∣ low n d i) (hu : u < q)
    (hb : b i ≡ pack d q u c [MOD low n d i])
    (ha : ∀ k ∈ s.erase i, b k = a k) (z : ℕ) :
    (∑ y ∈ range q, profile n s d b (pack d q y z)) + rebate n s d q a i c u z =
      ∑ y ∈ range q, rest n d i * gain n s d q a i z y := by
  have hh : rebate n s d q a i c u z =
      ∑ y ∈ range q, if y = u ∧ z ≡ c [MOD low n d i / q] then gain n s d q a i z y else 0 := by
    rw [sum_eq_single_of_mem u (mem_range.mpr hu)]
    · simp [rebate]
    exact fun y _ hy => ite_eq_right (fun he => hy he.1)
  rw [hh,← sum_add_distrib]
  exact sum_congr rfl fun y hy => point hp h hs hi hu hb ha (mem_range.mp hy) z

end
end Frontier.Anchor
