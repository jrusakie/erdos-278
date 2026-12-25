import Frontier.Align

/-! Residual moduli after one or more columns. -/
namespace Frontier.Peel
variable {I : Type*} {n : I → ℕ} {a b d t p k : ℕ}

theorem residual_pos (ha : 0 < a) (d : ℕ) : 0 < a / a.gcd d :=
  Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ ha)

theorem residual_val (ha : 0 < a) (hd : 0 < d) (p : ℕ) :
    (a / a.gcd d).factorization p = a.factorization p - d.factorization p := by
  rw [Nat.factorization_div (Nat.gcd_dvd_left a d),Finsupp.tsub_apply,
    Nat.factorization_gcd ha.ne' hd.ne',Finsupp.inf_apply]
  change a.factorization p - min (a.factorization p) (d.factorization p) = _
  omega

theorem residual_pair (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    (a.gcd b) / (a.gcd b).gcd d = (a / a.gcd d).gcd (b / b.gcd d) := by
  have h := Nat.gcd_pos_of_pos_left b ha
  have h₁ := residual_pos ha d
  have h₂ := residual_pos hb d
  apply Nat.eq_of_factorization_eq (residual_pos h d).ne'
    (Nat.gcd_pos_of_pos_left _ h₁).ne'
  intro p
  rw [residual_val h hd,Nat.factorization_gcd h₁.ne' h₂.ne',Finsupp.inf_apply,
    residual_val ha hd,residual_val hb hd,Nat.factorization_gcd ha.ne' hb.ne',Finsupp.inf_apply]
  change min (a.factorization p) (b.factorization p) - d.factorization p =
    min (a.factorization p - d.factorization p) (b.factorization p - d.factorization p)
  omega

theorem rest_next (hn : ∀ i, 0 < n i) (hd : 0 < d) (ht : 0 < t) :
    rest (rest n d) t = rest n (d*t) := by
  funext i
  have hi := hn i
  have hj := residual_pos hi d
  apply Nat.eq_of_factorization_eq (residual_pos hj t).ne' (residual_pos hi (d*t)).ne'
  intro p
  rw [residual_val hj ht,residual_val hi hd,residual_val hi (Nat.mul_pos hd ht),
    Nat.factorization_mul hd.ne' ht.ne',Finsupp.add_apply,Nat.sub_sub]

theorem common_power (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    (a.gcd b).gcd (p^k) =
      p^(min (min (a.factorization p) k) (min (b.factorization p) k)) := by
  have h := Nat.gcd_pos_of_pos_left b ha
  have hk : 0 < p^k := Nat.pow_pos hp.pos
  apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left _ h).ne' (Nat.pow_pos hp.pos).ne'
  intro x
  rw [Nat.factorization_gcd h.ne' hk.ne',Nat.factorization_gcd ha.ne' hb.ne',
    Finsupp.inf_apply,Finsupp.inf_apply,hp.factorization_pow,hp.factorization_pow]
  by_cases hx : p = x
  · subst x
    rw [Finsupp.single_eq_same,Finsupp.single_eq_same]
    change min (min (a.factorization p) (b.factorization p)) k = _
    omega
  · rw [Finsupp.single_eq_of_ne (Ne.symm hx),Finsupp.single_eq_of_ne (Ne.symm hx)]
    exact Nat.min_zero _

end Frontier.Peel
