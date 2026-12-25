import Frontier.Balance.Raw

/-! Prime preparation with a separate batch for each cell. -/
namespace Frontier.Balance
open Finset
open scoped Classical
noncomputable section
open Reserve Forcing Real
variable {R : ℕ → Prop} {S η u δ : ℝ} {k B : ℕ}

theorem portion (hr : Plenty R) (hu : 0 < u) (hd : 0 < δ) (k : ℕ) :
    ∃ t : Finset ℕ, (∀ p ∈ t, Nat.Prime p ∧ k < p ∧ R p) ∧
      u ≤ ∑ p ∈ t, w p ∧ ∑ p ∈ t, w p ≤ u+δ := by
  obtain ⟨l,hl⟩ := exists_nat_gt (1/δ)
  obtain ⟨s,hs,hh⟩ := hr (k+l) u
  have hw : u ≤ ∑ p ∈ s, w p :=
    hh.le.trans (sum_le_sum (fun p hp => (price (hs p hp).1.one_lt).1))
  let v := s.powerset.filter fun t => u ≤ ∑ p ∈ t, w p
  have hn : v.Nonempty := ⟨s,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hw⟩⟩
  obtain ⟨t,ht,hm⟩ := exists_min_image v Finset.card hn
  obtain ⟨ha,hb⟩ := mem_filter.mp ht
  have hsub := mem_powerset.mp ha
  have hy : t.Nonempty := by
    by_contra! h
    rw [h,sum_empty] at hb
    exact hu.not_ge hb
  obtain ⟨p,hp⟩ := hy
  have he : ∑ q ∈ t.erase p, w q < u := by
    by_contra! h
    exact (card_erase_lt_of_mem hp).not_ge (hm _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans hsub),h⟩))
  obtain ⟨hg,hk,_⟩ := hs p (hsub hp)
  have hc : (l:ℝ)+1 ≤ p := by exact_mod_cast (show l+1 ≤ p by omega)
  have hf : 1 < (p:ℝ) := by exact_mod_cast hg.one_lt
  have hδ : 1/((p:ℝ)-1) ≤ δ := by
    rw [div_lt_iff₀ hd] at hl
    rw [div_le_iff₀ (by linarith : 0 < (p:ℝ)-1)]
    linarith [mul_le_mul_of_nonneg_right hc hd.le]
  refine ⟨t,fun p hp => ?_,hb,?_⟩
  · obtain ⟨h₁,h₂,h₃⟩ := hs p (hsub hp)
    exact ⟨h₁,by omega,h₃⟩
  rw [← add_sum_erase t w hp]
  linarith [(price hg.one_lt).2]

variable {J : Type} [Fintype J] [Nonempty J] {C : Chart J} {v : J → ℕ}

theorem setup (hr : Plenty R) (hv : ∀ i, 0 < v i) (hs : 0 < S)
    (hm : C.M*S ≤ 1/4) (k B : ℕ) (I : Finset J) :
    ∃ (s : Finset ℕ) (a : ℕ → J), (∀ p ∈ s, Nat.Prime p ∧ k < p ∧ B < p ∧ R p ∧ a p ∈ I) ∧
      ∀ i ∈ I, 4*C.c i*S ≤ raw s v a i ∧ raw s v a i ≤ (4*C.c i+C.ε)*S := by
  induction I using Finset.induction_on with
  | empty => exact ⟨∅,fun _ => Classical.arbitrary _,by simp,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨s,a,ha,hh⟩ := ih
    let u := log (2*(v i:ℝ)) - (4*C.c i+C.ε)*S
    have hu : 0 < u := by
      have hb : 4*(C.c i:ℝ)+C.ε ≤ C.M :=
        (single_le_sum (f := fun j => 4*(C.c j:ℝ)+C.ε)
          (fun j _ => add_nonneg (by positivity) C.small.le) (mem_univ i)).trans C.cap
      have hl := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
      rw [log_div (by norm_num) (by norm_num),log_one] at hl
      have hv' : (1:ℝ) ≤ v i := by exact_mod_cast hv i
      unfold u
      linarith [log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ 2*v i by linarith),
        mul_le_mul_of_nonneg_right hb hs.le]
    obtain ⟨t,ht,hl,he⟩ := portion hr hu (mul_pos C.small hs) (k+B+s.sup id)
    have hd : Disjoint s t := by
      apply disjoint_left.mpr
      intro p hp hx
      have hg : p ≤ s.sup id := le_sup (f := id) hp
      have hh := (ht p hx).2.1
      omega
    let b (p : ℕ) := if p ∈ s then a p else i
    have hb : raw s v b = raw s v a := raw_congr v (fun _ hp => ite_eq_left hp)
    have hf (p) (hp : p ∈ t) : b p = i := ite_eq_right (disjoint_right.mp hd hp)
    refine ⟨s ∪ t,b,?_,?_⟩
    · intro p hp
      rcases mem_union.mp hp with hp|hp
      · obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := ha p hp
        exact ⟨h₁,h₂,h₃,h₄,by rw [show b p = a p from ite_eq_left hp]; exact mem_insert_of_mem h₅⟩
      obtain ⟨hp',hk,hR⟩ := ht p hp
      exact ⟨hp',by omega,by omega,hR,by rw [hf p hp]; exact mem_insert_self ..⟩
    intro j hj
    rw [raw_union hd,hb]
    rcases mem_insert.mp hj with hj|hj
    · subst j
      have hg : amount t b i = ∑ p ∈ t, w p :=
        sum_congr rfl fun p hp => ite_eq_left (hf p hp)
      rw [hg,raw]
      have hzero : amount s a i = 0 := by
        apply sum_eq_zero
        intro p hp
        exact ite_eq_right (by intro heq; exact hi (heq ▸ (ha p hp).2.2.2.2))
      rw [hzero]
      unfold u at hl he
      constructor <;> linarith
    have hzero : amount t b j = 0 := by
      apply sum_eq_zero
      intro p hp
      exact ite_eq_right (by rw [hf p hp]; rintro rfl; contradiction)
    rw [hzero,sub_zero]
    exact hh j hj

end
end Frontier.Balance
