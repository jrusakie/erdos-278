import Frontier.Orbit.Prices
import Frontier.Layered.Frontier
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! No interactions upstairs. The interface can meet different rows
at different divisors and share factors with the high moduli. -/
namespace Frontier.Orbit
open Finset Relabel Menu
open scoped Classical
noncomputable section

variable {I : Type*} {n a b : I → ℕ} {s : Finset I} {d : ℕ}

structure Private (n : I → ℕ) (s : Finset I) (d : ℕ) : Prop where
  pos : ∀ i, 0 < n i
  divides : d ∣ spanOf n s
  large : ∀ i ∈ s, 1 < rest n d i
  sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (rest n d i) (rest n d j)

theorem Private.dpos (h : Private n s d) : 0 < d :=
  Nat.pos_of_dvd_of_pos h.divides (span_pos h.pos _)

theorem split_at (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n s) (a : I → ℕ) :
    ∃ c, ∀ x < d, profile n s d a x = Cut.gap (rest n d) s (slice n s d a x) c := by
  choose c _ hc using fun i => pack_repr (span_pos hn s) hd (a i)
  have he : profile n s d a = profile n s d (Cut.labels n s d (Cut.left d a) c) := by
    have hw : free n s a = free n s (Cut.labels n s d (Cut.left d a) c) := by
      funext y
      unfold free
      apply if_congr _ rfl rfl
      refine forall_congr' fun i => forall_congr' fun hi => ?_
      unfold Cut.labels Cut.left
      rw [hc, Nat.mod_mod_of_dvd _ (show n i ∣ spanOf n s from dvd_lcm hi)]
    rw [profile,profile,hw]
  rw [he]
  refine ⟨c,fun x hx => ?_⟩
  rw [Cut.cell hn hd _ _ hx]
  have hs : ∀ i ∈ s, Cut.left d a i ≡ a i [MOD (n i).gcd d] :=
    fun i _ => (Nat.mod_modEq _ d).of_dvd (Nat.gcd_dvd_right _ _)
  rw [Layered.slice_eq hs]

theorem factors (h : Private n s d) (a : I → ℕ) {x : ℕ} (hx : x < d) :
    profile n s d a x = ∏ i ∈ s, if x ≡ a i [MOD (n i).gcd d] then rest n d i - 1 else rest n d i := by
  let r := rest n d
  let t := slice n s d a x
  have ht : t ⊆ s := filter_subset _ _
  have hp := Cut.positive h.pos d
  have hc : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Nat.Coprime (r i) (r j) :=
    fun i hi j hj => h.sep i (ht hi) j (ht hj)
  have hl : spanOf r s = ∏ i ∈ s, r i := lcm_eq_prod (fun i hi j hj => h.sep i hi j hj)
  have hl' : spanOf r t = ∏ i ∈ t, r i := lcm_eq_prod (fun i hi j hj => hc i hi j hj)
  obtain ⟨c,hf⟩ := split_at h.pos h.divides a
  rw [hf _ hx,Layered.stretch hp ht,pairwise_count hp hc,hl,hl',prod_ite]
  have hq : 0 < ∏ i ∈ t, r i := prod_pos fun i _ => hp i
  have hs : s \ t = s.filter (fun i => ¬ x ≡ a i [MOD (n i).gcd d]) := by
    ext i
    simp only [t,slice,mem_sdiff,mem_filter]; tauto
  rw [← prod_sdiff (f := r) ht,Nat.mul_div_cancel _ hq,hs,Nat.mul_comm]
  rfl

theorem regular (h : Private n s d) (a : I → ℕ) : 0 < volume d (profile n s d a) := by
  refine prod_pos fun x hx => ?_
  rw [factors h a (mem_range.mp hx)]
  refine prod_pos fun i hi => ?_
  have := h.large i hi
  split <;> omega

theorem fixed (h : Private n s d) (a : I → ℕ) :
    volume d (profile n s d a) = ∏ i ∈ s,
      (rest n d i - 1)^(d / (n i).gcd d) * rest n d i ^ (d - d / (n i).gcd d) := by
  unfold volume
  rw [prod_congr rfl fun x hx => factors h a (mem_range.mp hx),prod_comm]
  refine prod_congr rfl fun i hi => ?_
  let e := (n i).gcd d
  let p := fun x => x ≡ a i [MOD e]
  have hh : ((range d).filter p).card = d/e := by
    rw [card_filter]
    exact constant_project (Nat.gcd_dvd_right _ _) (Nat.mod_lt _
      (Nat.gcd_pos_of_pos_left _ (h.pos i)))
  have he : ((range d).filter (fun x => ¬p x)).card = d-d/e := by
    have hc := card_filter_add_card_filter_not (s := range d) p
    rw [card_range,hh] at hc
    omega
  rw [prod_ite,prod_const,prod_const,hh,he]

end
end Frontier.Orbit
