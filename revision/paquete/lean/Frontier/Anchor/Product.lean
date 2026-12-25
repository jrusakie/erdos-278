import Frontier.Anchor.Place

/-! Sum a product of one-coordinate factors without visiting the
joint period. No extra independence assumption within a coordinate. -/
namespace Frontier.Anchor
open Finset Orbit
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
variable {D : Finset ℕ}

theorem split_sum {p : ℕ} (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (F H : Vector) :
    (∑ x ∈ range (p*q), F (x % p) * H (x % q)) =
    (∑ x ∈ range p, F x) * ∑ y ∈ range q, H y := by
  have he := fibre_product hp hq (one_dvd _) (dvd_of_eq hc.gcd_eq_one) (Nat.zero_lt_one) F H
  have hl : p.lcm q = p*q := by
    rw [Nat.lcm_eq_mul_div,hc.gcd_eq_one,Nat.div_one]
  simpa only [hl,Nat.gcd_one_right,project,Nat.mod_one,↓reduceIte] using he

def Base (D : Finset ℕ) :=
  (∀ q ∈ D, 0 < q) ∧ (∀ q ∈ D, ∀ t ∈ D, q ≠ t → Nat.Coprime q t)

theorem product (h : Base D) (F : ℕ → Vector) :
    (∑ x ∈ range (∏ q ∈ D, q), ∏ q ∈ D, F q (x % q)) =
    ∏ q ∈ D, ∑ x ∈ range q, F q x := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert p D hp ih =>
    have hp' := h.1 p (mem_insert_self _ _)
    have ht (q : ℕ) (hq : q ∈ D) : q ∈ insert p D := mem_insert_of_mem hq
    have hh : Base D := ⟨fun q hq => h.1 q (ht q hq),
      fun q hq t ht' => h.2 q (ht q hq) t (ht t ht')⟩
    let m := ∏ q ∈ D, q
    let H := fun x => ∏ q ∈ D, F q (x % q)
    have hm : 0 < m := prod_pos hh.1
    have hc : p.Coprime m := Nat.Coprime.prod_right (fun j hj =>
      h.2 p (mem_insert_self _ _) _ (ht j hj) (fun he => hp (he.symm ▸ hj)))
    have he (x) : (∏ q ∈ D, F q (x % q)) = H (x % m) :=
      prod_congr rfl fun q hq => by
        rw [Nat.mod_mod_of_dvd _ (show q ∣ m from dvd_prod_of_mem _ hq)]
    rw [prod_insert hp,prod_insert hp,← ih hh,← split_sum hp' hm hc (F p) H]
    exact sum_congr rfl fun x _ => by rw [prod_insert hp,he]

end
end Frontier.Anchor
