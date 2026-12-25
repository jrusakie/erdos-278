import Frontier.Seal.Density
import Frontier.Prescribe.All

/-! Any graph, on the same prefix, occurs inside a unique optimal
meeting graph of a larger independent-product instance. -/
namespace Frontier.Seal
open Finset Orbit Menu
open scoped Classical
noncomputable section
open Prescribe
variable {I : Type} [Fintype I] {n p : I → ℕ}

theorem decorated (h : Tags n p) (a : I → ℤ) (k : ℕ) :
    let d := spanOf n univ
    let s := rows n p
    ∃ (t : Finset ℕ) (b : ℕ → ℤ), Extra s t d k ∧ Private Family.size (s ∪ t) d ∧
      (P s).gcd (P t) = d ∧ (∀ i, b (added n p i) = a i) ∧ Characterizes (s ∪ t) b ∧
      Forces n p a t := by
  let x := Function.extend (added n p) a (fun _ => 0)
  obtain ⟨t,b,ht,hu,hg,hb,hc⟩ := prescribe h.separate x k
  have he (i) : b (added n p i) = a i := (hb _ (mem_image_of_mem _ (mem_univ i))).trans
    (h.injective.extend_apply a (fun _ => 0) i)
  refine ⟨t,b,ht,hu,hg,he,hc,?_⟩
  intro y hy i j e hi hj
  have hh := (hc y).2.mp hy (embed n p t i) (embed n p t j) e
    (hi.trans (dvd_mul_right _ _)) (hj.trans (dvd_mul_right _ _))
  simpa only [embed,he] using hh

theorem graphs (I : Type) [Fintype I] [LinearOrder I] :
    ∃ n p : I → ℕ, Tags n p ∧ Function.Injective (added n p) ∧
      number Family.size (rows n p) (spanOf n univ) = 2^(Fintype.card I).choose 2 ∧
      ∀ G : I → I → Prop, ∀ k, ∃ (t : Finset ℕ) (b : ℕ → ℤ),
        Extra (rows n p) t (spanOf n univ) k ∧
        Private Family.size (rows n p ∪ t) (spanOf n univ) ∧
        Characterizes (rows n p ∪ t) b ∧ Shows (added n p) G (b ∘ added n p) ∧
        ∀ y : ↥(rows n p ∪ t) → ℤ, den _ y → Shows (added n p) G (y ∘ embed n p t) := by
  obtain ⟨q,hq,_,hi⟩ := choose_primes (I × I) 1
  let n := base q
  obtain ⟨p,hp⟩ := Prescribe.available (Prescribe.positive hq)
  have he (i j : I) (h : i < j) : ((n i).gcd (n j)).Prime := by
    rw [show (n i).gcd (n j) = q (i,j) from pair hq hi h]
    exact hq _
  refine ⟨n,p,hp,hp.injective,?_,?_⟩
  · obtain ⟨S,hS,heq,_⟩ := Orbit.exact hp.separate
    exact heq.symm.trans (Prescribe.size hp he (Prescribe.realize hq hi) hS)
  intro G k
  obtain ⟨a,ha⟩ := Prescribe.realize hq hi G
  obtain ⟨t,b,ht,hu,_,hb,hc,hf⟩ := decorated hp a k
  refine ⟨t,b,ht,hu,hc,?_,?_⟩
  · intro i j hij
    rw [Function.comp_apply,Function.comp_apply,hb,hb,hp.gcd hij.ne]
    exact ha _ _ hij
  intro y hy i j hij
  rw [hp.gcd hij.ne]
  exact (ha _ _ hij).trans (hf _ hy i j _ (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))

end
end Frontier.Seal
