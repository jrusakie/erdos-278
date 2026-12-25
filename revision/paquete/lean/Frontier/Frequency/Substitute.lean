import Frontier.Frequency.Virtual

/-! A true right placement can now be replaced by its menu without
any left labels. The inequality is simultaneous across all samples. -/
namespace Frontier.Frequency
open Finset Menu Rays Tariff Separation
open scoped Classical
noncomputable section
variable {d e f p q D : ℕ} {u v z : Vector} {L R S : Finset Vector}
variable {I : Type*} {n a b : I → ℕ} {s t : Finset I}
theorem many {J : Type*} (h : PriceLe e (↑R) v)
    (hq : 0 < q) (he : e ∣ q)
    (A : Finset J) (B : J → Finset I)
    (hn : ∀ j ∈ A, ∀ i ∈ B j, n i ∣ q) (b : I → ℕ) :
    ∃ r ∈ R, ∃ b' : I → ℕ,
      (∑ j ∈ A, observe n (B j) q (fun x => r (x % e)) b') ≤
      ∑ j ∈ A, observe n (B j) q (fun x => v (x % e)) b := by
  choose c _ hc using fun i => pack_repr hq he (b i)
  obtain ⟨r,hr,φ,hφ⟩ := h.family (A ×ˢ range (q/e))
    (fun p => active n (B p.1) e b c p.2)
    (fun z _ => legal_active n _ (Nat.pos_of_dvd_of_pos he hq) b c _)
  refine ⟨r,hr,repaint n q e b c φ,?_⟩
  rw [sum_product, sum_product] at hφ
  refine le_of_eq_of_le (sum_congr rfl fun j hj =>
    price_identity hq he (hn j hj) b c φ r) (le_trans hφ ?_)
  exact le_of_eq (sum_congr rfl fun j hj => (base_price hq he (hn j hj) b c hc v).symm)

theorem replace (hp : 0 < p) (hq : 0 < q) (hd : 0 < d)
    (w : Law (p.gcd (q.lcm d))) (hv : PriceLe (q.gcd (p.lcm d)) (↑R) v)
    (ψ : Ink) (k : ℕ) (T : ℕ → Test) (hT : ∀ i < k, Legal d (T i)) :
    ∃ r ∈ R, ∃ φ ∈ paints (p.gcd (q.lcm d)), ∃ ψ' : Ink,
      invoice d (combine p q d (view w φ) r) ψ' k T ≤
      invoice d (combine p q d (view w Prod.snd) v) ψ k T := by
  let e := p.gcd (q.lcm d)
  let m := middle p q d
  let A := range k ×ˢ copies w
  let B := fun j : ℕ × (Σ _ : Pattern e, ℕ) => j.2.1.val.disjSum (T j.1)
  have he : 0 < e := Nat.gcd_pos_of_pos_left _ hp
  have hm : 0 < m := Nat.lcm_pos (Nat.gcd_pos_of_pos_left _ hp) hd
  have ha : ∀ j ∈ A, ∀ i ∈ B j, side i ∣ m := by
    intro j hj i hi
    rcases mem_disjSum.mp hi with ⟨a,hs,rfl⟩ | ⟨a,hs,rfl⟩
    · exact (((mem_catalogue he).mp j.2.1.property) a hs).1.trans (shared_dvd hp hq hd)
    exact (hT _ (mem_range.mp (mem_product.mp hj).1) a hs).1.trans (Nat.dvd_lcm_right _ _)
  obtain ⟨r,hr,b',hh⟩ := many hv hm (other_dvd hp hq hd) A B ha (Sum.elim Prod.snd ψ)
  let φ' : Ink := fun a => b' (.inl a)
  let ψ' : Ink := fun a => b' (.inr a)
  obtain ⟨φ,hφ,h⟩ := paint w φ'
  refine ⟨r,hr,φ,hφ,ψ',?_⟩
  have hb : Sum.elim φ' ψ' = b' := by funext i; cases i <;> rfl
  rw [h,total hp hq hd w r φ' ψ' _ _ hT,total hp hq hd w v Prod.snd ψ _ _ hT,hb]
  exact hh

end
end Frontier.Frequency
