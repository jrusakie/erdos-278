import Frontier.Sieve.Level

/-! Local sparsity makes the shared heights fall geometrically
when grouped into short blocks. -/
namespace Frontier.Sieve
open Finset Peel
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {n a b : I → ℕ} {G H : Edges I}
variable {i j u v : I} {d p k r s w h : ℕ} {x : I × ℕ}
variable {t m : ℕ}

def Thin (G : Edges I) (w : ℕ) :=
  ∀ S : Finset I, (∑ i ∈ S, (near G i ∩ S).card) ≤ 2*w*S.card

theorem many (hn : ∀ i, 0 < n i) (hr : Fintype.card I ≤ r)
    (hs : Stable n (moves I r (height n)) G) (hp : p.Prime)
    (hi : i ∈ users n G p (t + m*bits r)) :
    m ≤ (high n G p t i).card := by
  induction m generalizing t with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [Nat.succ_mul,← add_assoc,add_right_comm] at hi
    have hu := ih (t:=t+bits r) hi
    have hi' : i ∈ users n G p t := descending (by omega) hi
    obtain ⟨j,hj,hk⟩ := (level_count hn hr hs hp hi').2
    have hh : high n G p (t+bits r) i ⊆ high n G p t i := by
      intro u ha
      obtain ⟨he,hb⟩ := mem_high.mp ha
      exact mem_high.mpr ⟨he,by omega⟩
    exact Nat.succ_le_of_lt (hu.trans_lt (card_lt_card ⟨hh,
      fun hb => hk.not_gt (mem_high.mp (hb hj)).2⟩))

theorem density (hG : Simple G) (hw : Thin G w)
    {A : Finset I} (ht : A ⊆ users n G p t)
    (hl : ∀ i ∈ A, k ≤ (high n G p t i).card) :
    k*A.card ≤ 2*w*(users n G p t).card := by
  have hh (i : I) (hi : i ∈ A) :
      k ≤ (near G i ∩ users n G p t).card :=
    (hl i hi).trans (card_le_card (subset_inter (filter_subset _ _) (neighbors hG)))
  refine le_trans ?_ (hw _)
  rw [mul_comm k,← smul_eq_mul,← sum_const]
  exact (sum_le_sum hh).trans (sum_le_sum_of_subset ht)

theorem prime_le (hn : ∀ i, 0 < n i) (hr : Fintype.card I ≤ r)
    (hs : Stable n (moves I r (height n)) G) (hG : Simple G) (hw : Thin G w)
    (hp : p.Prime) (hi : i ∈ users n G p t) : p ≤ 2*w :=
  Nat.le_of_mul_le_mul_right (density hG hw (A:=users n G p t) Subset.rfl
    (fun _ hu => (level_count hn hr hs hp hu).1)) (card_pos.mpr ⟨_,hi⟩)

theorem half (hn : ∀ i, 0 < n i) (hr : Fintype.card I ≤ r)
    (hs : Stable n (moves I r (height n)) G) (hG : Simple G) (hw : Thin G w)
    (hp : p.Prime) (t : ℕ) :
    2*(users n G p (t+4*w*bits r)).card ≤ (users n G p t).card := by
  by_cases hu : (users n G p t).Nonempty
  · obtain ⟨i,hi⟩ := hu
    have hv := hp.two_le.trans (prime_le hn hr hs hG hw hp hi)
    have hh := density hG hw (descending (Nat.le_add_right t (4*w*bits r)))
      (fun _ hi => many hn hr hs hp hi)
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2*w by omega)
    rw [← mul_assoc,show 2*w*2 = 4*w by omega]
    exact hh
  have he : users n G p (t+4*w*bits r) = ∅ := not_nonempty_iff_eq_empty.mp
    (fun h => hu (h.mono (descending (Nat.le_add_right _ _))))
  rw [he,card_empty,mul_zero]
  exact Nat.zero_le _

end
end Frontier.Sieve
