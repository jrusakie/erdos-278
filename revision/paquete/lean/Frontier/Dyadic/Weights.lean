import Frontier.Dyadic.Masks

/-! The integer gap lets finite dyadic samples test every integer weight. -/
namespace Frontier.Dyadic
open Finset
open scoped Classical
noncomputable section

variable {U : Set Vector} {v : Vector} {K n a b k c : ℕ}

theorem fresh (hK : K.Coprime 2) (i : ℕ) : ¬ moduli i ∣ 2*K := by
  intro hi
  have hd : 2*2 ∣ moduli i := pow_dvd_pow 2 (show 2 ≤ i+1+1 by omega)
  exact (Nat.prime_two.coprime_iff_not_dvd.mp hK.symm)
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (hd.trans hi))

theorem sample (hK : K.Coprime 2) (h : DistinctTailLe (2*K) 2 U v)
    (hc : 0 < c) (hle : c ≤ 2^k) :
    ∃ u ∈ U, 2^k * low u + c * high u ≤ 2^k * low v + c * high v := by
  let t := 2^k - c
  obtain ⟨s,hs,hl,hr⟩ := masks k t (by dsimp [t]; omega)
  have he : ∃ y < 2, v y = high v := by
    rcases le_total (v 0) (v 1) with h'|h'
    · exact ⟨1,by decide,(max_eq_right h').symm⟩
    · exact ⟨0,by decide,(max_eq_left h').symm⟩
  obtain ⟨y,hy,hv⟩ := he
  obtain ⟨b,_,hcost⟩ := hr v y hy
  rw [hv] at hcost
  have hg : (2*K).gcd (period k) = 2 := by
    rw [period,pow_succ',Nat.gcd_mul_left,(hK.pow_right k).gcd_eq_one,Nat.mul_one]
  have hi : Function.Injective moduli := fun i j he =>
    Nat.succ.inj (Nat.succ.inj (Nat.pow_right_injective (by decide : 2 ≤ 2) he))
  obtain ⟨u,hu,z,hz⟩ := h ℕ moduli s (period k) (Nat.two_pow_pos _) hg
    (fun _ h => divides (mem_range.mp (hs h))) hi.injOn (fun i _ => fresh hK i) b
  change score s k u z ≤ score s k v b at hz
  have hv := hl u z
  have ht (w : Vector) : 2^k * (w 0 + w 1) =
      2^k * low w + c * high w + t * high w := by
    rw [Nat.add_assoc,← Nat.add_mul,show c+t=2^k by dsimp [t]; omega,
      ← Nat.mul_add]
    exact congrArg _ (min_add_max (w 0) (w 1)).symm
  rw [ht] at hcost hv
  exact ⟨u,hu,by omega⟩

theorem rounded (hn : 0 < n) (hb : b ≤ a) :
    ∃ c, 0 < c ∧ c ≤ n ∧ n*b ≤ a*c ∧ a*c ≤ n*b+a := by
  rcases hb.eq_or_lt with he|hl
  · subst b
    exact ⟨n,hn,le_rfl,by rw [Nat.mul_comm],by rw [Nat.mul_comm]; omega⟩
  have ha : 0 < a := by omega
  have hm : n*b/a < n := (Nat.div_lt_iff_lt_mul ha).mpr (Nat.mul_lt_mul_of_pos_left hl hn)
  have hr := Nat.mod_add_div (n*b) a
  have ht := Nat.mod_lt (n*b) ha
  exact ⟨n*b/a+1,Nat.succ_pos _,hm,by rw [Nat.mul_add,Nat.mul_one]; omega,
    by rw [Nat.mul_add,Nat.mul_one]; omega⟩

theorem integer_gap {u : Vector} (he : n*b ≤ a*c) (hf : a*c ≤ n*b+a)
    (hn : a * high v < n)
    (hw : n * low u + c * high u ≤ n * low v + c * high v) :
    a * low u + b * high u ≤ a * low v + b * high v := by
  have h₁ := Nat.mul_le_mul_right (high u) he
  have h₂ := Nat.mul_le_mul_right (high v) hf
  have h₃ := Nat.mul_le_mul_left a hw
  by_contra h
  have h₄ := Nat.mul_le_mul_left n (Nat.lt_of_not_ge h)
  simp only [Nat.succ_eq_add_one,Nat.mul_add,Nat.add_mul,Nat.mul_one] at h₁ h₂ h₃ h₄
  simp only [Nat.mul_assoc,Nat.mul_left_comm] at h₁ h₂ h₃ h₄ hn
  omega

def Weights (U : Set Vector) (v : Vector) :=
  ∀ a b : ℕ, b ≤ a → ∃ u ∈ U, a * low u + b * high u ≤ a * low v + b * high v

theorem weights (hK : K.Coprime 2) (h : DistinctTailLe (2*K) 2 U v) :
    Weights U v := by
  intro a b hb
  let k := a * high v
  obtain ⟨c,hc,hle,he,hf⟩ := rounded (Nat.two_pow_pos k) hb
  obtain ⟨u,hu,hw⟩ := sample hK h hc hle
  exact ⟨u,hu,integer_gap he hf Nat.lt_two_pow_self hw⟩

end
end Frontier.Dyadic
