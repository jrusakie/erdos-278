import Frontier.Balance.Follow

/-! Any near rival surviving the two changes of scale must have
zero discrepancy in each cell. -/
namespace Frontier.Balance
open Finset
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] {K μ S T : ℝ} {r t z y : J → ℝ} {f : J → J}
variable {Z Y : Finset (J → ℝ)}
variable {V : ℝ → (J → ℝ) → Finset (J → ℝ) → Prop}

theorem Scheme.improve (h : Scheme K μ V) (hl : Least V S r Z) (hz : z ∈ Z)
    (hf : ∀ i, |z i - pack f r i| ≤ S/2) : ∀ i, |z i - pack f r i| ≤ (μ*S)/2 := by
  obtain ⟨t,_,ht,y,_,hy,g,hg⟩ := h.follow hl hz (Or.inr rfl)
  have he : μ*(μ*S) ≤ μ*S := mul_le_of_le_one_left
    (mul_pos h.ratio.pos (h.shape hl.mem).pos).le (by linarith [h.ratio.bound])
  have hfg := determine (h.shape hl.mem) hf
    (short h.ratio (h.shape hl.mem) (h.shape ht.mem) he hg hy)
  subst g
  intro i
  refine (read (h.shape ht.mem) hg hy i).trans ?_
  linarith [mul_le_mul_of_nonneg_right h.ratio.tiny (mul_pos h.ratio.pos (h.shape hl.mem).pos).le]

theorem Scheme.iterate (h : Scheme K μ V) (n : ℕ) (hl : Least V S r Z) (hz : z ∈ Z)
    (hf : ∀ i, |z i - pack f r i| ≤ S/2) : ∀ i, |z i - pack f r i| ≤ μ^n*S/2 := by
  induction n generalizing S r Z z with
  | zero => simpa only [pow_zero,one_mul] using hf
  | succ n ih =>
    obtain ⟨t,_,ht,y,hy,hw,g,hg⟩ := h.follow hl hz (Or.inl rfl)
    have hfg := determine (h.shape hl.mem) hf
      (short h.ratio (h.shape hl.mem) (h.shape ht.mem) le_rfl hg hw)
    subst g
    have he (i) : y i - pack f t i = z i - pack f r i := by rw [hg i,add_sub_cancel_right]
    have hb (i) : |y i - pack f t i| ≤ μ*S/2 := by rw [he]; exact h.improve hl hz hf i
    intro i
    rw [← he,pow_succ,mul_assoc]
    exact ih ht hy hb i

theorem Scheme.clean (h : Scheme K μ V) : ∃ S r, V S r ∅ := by
  have hex : ∃ n, ∃ S r Z, V S r Z ∧ Z.card = n := by
    obtain ⟨S,r,Z,hz⟩ := h.start
    exact ⟨_,_,_,_,hz,rfl⟩
  obtain ⟨S,r,Z,hz,he⟩ := Nat.find_spec hex
  have hl : Least V S r Z := ⟨hz,fun {T t Y} hy => he.trans_le (Nat.find_min' hex ⟨T,t,Y,hy,rfl⟩)⟩
  refine ⟨S,r,?_⟩
  suffices Z = ∅ by rwa [← this]
  apply eq_empty_iff_forall_notMem.mpr
  intro z hm
  obtain ⟨t,_,ht,y,_,hy,f,hf⟩ := h.follow hl hm (Or.inl rfl)
  have hb := short h.ratio (h.shape hz) (h.shape ht.mem) le_rfl hf hy
  apply h.exclude hz z hm f
  funext i
  by_contra hn
  have ha := abs_pos.mpr (sub_ne_zero.mpr hn)
  have hs := (h.shape hz).pos
  obtain ⟨n,hlt⟩ := exists_pow_lt_of_lt_one (div_pos ha hs)
    (show μ < 1 by linarith [h.ratio.bound])
  rw [lt_div_iff₀ hs] at hlt
  linarith [h.iterate n hl hm hb i]

end
end Frontier.Balance
