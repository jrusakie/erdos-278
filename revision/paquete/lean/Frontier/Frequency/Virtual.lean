import Frontier.Frequency.Law

/-! A multiset of virtual observations. Two sorts of tags share the
same arithmetic coordinates but may have different labels. -/
namespace Frontier.Frequency
open Finset Menu Rays Tariff Separation
open scoped Classical
noncomputable section
variable {d e f p q D : ℕ} {u v z : Vector} {L R S : Finset Vector}
variable {I : Type*} {n a b : I → ℕ} {s t : Finset I}
abbrev side := withTests (Prod.fst : Atom → ℕ)

def copies (w : Law e) :=
  univ.sigma fun T : Pattern e => range (w T)

theorem one (hp : 0 < p) (hq : 0 < q) (hd : 0 < d)
    (w : Law (p.gcd (q.lcm d))) (v : Vector) (φ ψ : Ink) {T : Test} (hT : Legal d T) :
    response d (combine p q d (view w φ) v) ψ T =
      ∑ S ∈ copies w, observe side (S.1.val.disjSum T) (middle p q d)
        (fun x => v (x % q.gcd (p.lcm d))) (Sum.elim φ ψ) := by
  let e := p.gcd (q.lcm d)
  have he : 0 < e := Nat.gcd_pos_of_pos_left _ hp
  dsimp only [combine]
  rw [Relax.shared hp hq hd,Relax.shared' hp hq hd,see_profile hd hT]
  unfold copies
  rw [sum_sigma]
  simp only [sum_const,card_range,smul_eq_mul,observe,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [entry _ _ (Nat.mod_lt x he),sum_mul]
  have hh (S : Pattern e) :
      avoids side (S.val.disjSum T) (Sum.elim φ ψ) x ↔
      Miss S.val φ (x % e) ∧ Miss T ψ x := by
    rw [add_tests,miss_mod ((mem_catalogue he).mp S.property)]
    rfl
  by_cases ht : Miss T ψ x
  · rw [ite_eq_left ht]
    apply sum_congr rfl
    intro S _
    rw [hh]
    by_cases h : Miss S.val φ (x % e) <;> simp only [h,ht,true_and,ite_true,
      false_and,ite_false,zero_mul,mul_zero]
  rw [ite_eq_right ht]
  symm
  exact sum_eq_zero fun S _ => by rw [hh,ite_eq_right (fun h => ht h.2),mul_zero]

theorem total (hp : 0 < p) (hq : 0 < q) (hd : 0 < d)
    (w : Law (p.gcd (q.lcm d))) (v : Vector) (φ ψ : Ink)
    (k : ℕ) (T : ℕ → Test) (hT : ∀ i < k, Legal d (T i)) :
    invoice d (combine p q d (view w φ) v) ψ k T =
      ∑ j ∈ range k ×ˢ copies w, observe side (j.2.1.val.disjSum (T j.1)) (middle p q d)
        (fun x => v (x % q.gcd (p.lcm d))) (Sum.elim φ ψ) := by
  rw [sum_product]
  exact sum_congr rfl fun i hi => one hp hq hd w v φ ψ (hT i (mem_range.mp hi))

theorem shared_dvd (hp : 0 < p) (hq : 0 < q) (hd : 0 < d) :
    p.gcd (q.lcm d) ∣ middle p q d :=
  (Relax.shared hp hq hd) ▸ Nat.gcd_dvd_right p (middle p q d)

theorem other_dvd (hp : 0 < p) (hq : 0 < q) (hd : 0 < d) :
    q.gcd (p.lcm d) ∣ middle p q d :=
  (Relax.shared' hp hq hd) ▸ Nat.gcd_dvd_right q (middle p q d)

end
end Frontier.Frequency
