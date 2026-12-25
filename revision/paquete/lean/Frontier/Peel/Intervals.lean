import Frontier.Peel.Reverse

/-! A class modulo p^d occupies a block of length p^(k-d) in a
row of length p^k. Shared prefixes are exactly overlaps. -/
namespace Frontier.Peel

def start (p k d x : ℕ) := rev p d x * p^(k-d)

variable {p k d e x y : ℕ}

theorem fits (hp : 0 < p) (hd : d ≤ k) (x : ℕ) :
    start p k d x + p^(k-d) ≤ p^k := by
  rw [start,← Nat.succ_mul]
  have h := Nat.mul_le_mul_right (p^(k-d)) (show rev p d x + 1 ≤ p^d from digits hp d x)
  rwa [← pow_add,Nat.add_sub_of_le hd] at h

theorem aligned (p k d x : ℕ) : p^(k-d) ∣ start p k d x := dvd_mul_left _ _

theorem recover (hp : 0 < p) (hd : d ≤ k) (hx : x + p^(k-d) ≤ p^k)
    (hw : p^(k-d) ∣ x) :
    start p k d (read p d (x/p^(k-d))) = x := by
  have hh : x / p^(k-d) < p^d := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos hp),← pow_add,Nat.add_sub_of_le hd]
    exact (Nat.lt_add_of_pos_right (Nat.pow_pos hp)).trans_le hx
  rw [start,(decode hp hh).2,Nat.div_mul_cancel hw]

theorem overlap_aux {u v q w : ℕ} (hq : 0 < q) (hw : 0 < w) :
    u = v / q ↔ u*(q*w) < v*w+w ∧ v*w < u*(q*w)+q*w := by
  rw [← Nat.mul_assoc,← Nat.succ_mul v,← Nat.add_mul,← Nat.succ_mul u,
    Nat.mul_lt_mul_right hw,Nat.mul_lt_mul_right hw,Nat.lt_succ_iff,
    ← Nat.le_div_iff_mul_le hq,← Nat.div_lt_iff_lt_mul hq]
  omega

theorem overlap_of_le (hp : 0 < p) (hl : d ≤ e) (hk : e ≤ k) (x y : ℕ) :
    x ≡ y [MOD p^d] ↔ start p k d x < start p k e y + p^(k-e) ∧
                           start p k e y < start p k d x + p^(k-d) := by
  have he : p^(k-d) = p^(e-d) * p^(k-e) := by rw [← pow_add,show e-d+(k-e)=k-d by omega]
  rw [← same_prefix hp,← project_prefix hp hl y,start,start,he]
  exact overlap_aux (Nat.pow_pos hp) (Nat.pow_pos hp)

theorem overlap (hp : 0 < p) (hd : d ≤ k) (he : e ≤ k) (x y : ℕ) :
    x ≡ y [MOD p^(min d e)] ↔ start p k d x < start p k e y + p^(k-e) ∧
                                   start p k e y < start p k d x + p^(k-d) := by
  rcases Nat.le_total d e with h|h
  · rw [min_eq_left h]; exact overlap_of_le hp h he _ _
  · rw [min_eq_right h,and_comm,← overlap_of_le hp h hd]
    exact ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩

end Frontier.Peel
