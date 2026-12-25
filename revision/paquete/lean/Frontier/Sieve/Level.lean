import Frontier.Sieve.Smooth

/-! No large gap may precede the next shared digit at a vertex.
Each level with a user must still have at least p neighbours there. -/
namespace Frontier.Sieve
open Finset Peel
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {n a b : I → ℕ} {G H : Edges I}
variable {i j u v : I} {d p k r s w h : ℕ} {x : I × ℕ}
variable {t : ℕ}

def bits (r : ℕ) := Nat.log 2 r + 1

def high (n : I → ℕ) (G : Edges I) (p t : ℕ) (i : I) :=
  (near G i).filter fun j => t < (edge n i j).factorization p

def users (n : I → ℕ) (G : Edges I) (p t : ℕ) :=
  univ.filter fun i => (high n G p t i).Nonempty

theorem mem_high : j ∈ high n G p t i ↔ (i,j) ∈ G ∧ t < (edge n i j).factorization p := by
  rw [high,mem_filter,mem_near]

theorem user : i ∈ users n G p t ↔ (high n G p t i).Nonempty := by
  simp [users]

theorem descending (ht : s ≤ t) : users n G p t ⊆ users n G p s := by
  intro i hi
  obtain ⟨j,hj⟩ := user.mp hi
  obtain ⟨he,hp⟩ := mem_high.mp hj
  exact user.mpr ⟨j,mem_high.mpr ⟨he,ht.trans_lt hp⟩⟩

theorem neighbors (hG : Simple G) : high n G p t i ⊆ users n G p t := by
  intro j hj
  obtain ⟨he,hp⟩ := mem_high.mp hj
  apply user.mpr
  refine ⟨i,mem_high.mpr ⟨(hG i j he).2,?_⟩⟩
  rwa [edge,Nat.gcd_comm]

theorem high_eq (hn : ∀ i, 0 < n i) (hr : Fintype.card I ≤ r)
    (hs : Stable n (moves I r (height n)) G) (hp : p.Prime) (t : ℕ) (i : I) :
    high n G p t i = loose n G i (stride (alphabet r (height n)) p t) := by
  ext j
  rw [mem_high,mem_loose]
  exact and_congr_right (fun he => by
    rw [divides_stride hp (pos _ _) (edge_pos hn _ _) (limited hn hr hs he),not_le])

theorem level_count (hn : ∀ i, 0 < n i) (hr : Fintype.card I ≤ r)
    (hs : Stable n (moves I r (height n)) G) (hp : p.Prime) (hi : i ∈ users n G p t) :
    p ≤ (high n G p t i).card ∧
    ∃ j ∈ high n G p t i, (edge n i j).factorization p ≤ t+bits r := by
  let D := stride (alphabet r (height n)) p t
  have hd : 0 < D := Nat.mul_pos (Nat.pow_pos hp.pos) (Nat.ordCompl_pos p (pos r _).ne')
  obtain ⟨u,hu⟩ := user.mp hi
  obtain ⟨he,ht⟩ := mem_high.mp hu
  have hh : t < height n := ht.trans (low hn hp i u)
  have hu' : p ∣ edge n i u := by
    by_contra hl
    rw [Nat.factorization_eq_zero_of_not_dvd hl] at ht
    omega
  have hl : p ≤ r := small hp (hu'.trans (limited hn hr hs he))
  have hg := high_eq hn hr hs hp t i
  obtain ⟨j,hj,hc⟩ := blocked hs (exists_move i hp hl hh) (hg ▸ hu)
  rw [← hg] at hj hc
  have hz := (mem_high.mp hj).2
  have hm : p^((edge n i j).factorization p - t) ≤ (high n G p t i).card := by
    refine le_trans (Nat.le_of_dvd (residual_pos (edge_pos hn i j) D) ?_) hc
    apply (hp.pow_dvd_iff_le_factorization (residual_pos (edge_pos hn i j) D).ne').mpr
    rw [residual_val (edge_pos hn _ _) hd,level hp (pos _ _) t]
  refine ⟨le_trans (Nat.le_self_pow (by omega) _) hm,j,hj,?_⟩
  by_contra ht'
  have hu : 2^bits r ≤ p^((edge n i j).factorization p - t) :=
    (Nat.pow_le_pow_left hp.two_le (bits r)).trans (Nat.pow_le_pow_right hp.pos (by omega))
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) r).not_ge
    (hu.trans (hm.trans ((card_le_univ _).trans hr)))

end
end Frontier.Sieve
