import Frontier.Frozen.Read
import Mathlib.Data.Nat.GCD.BigOperators

/-! Testing menus against a fixed exterior. Even prime extensions
arbitrarily far away suffice for all nonnegative integer weights. -/
namespace Frontier.Frozen
open Finset Orbit
open scoped Classical
noncomputable section
variable {s : Finset ℕ} {a w u v : Vector} {d k B E P : ℕ} {U : Set Vector}

def Linear (d : ℕ) (U : Set Vector) (v : Vector) :=
  ∀ w, ∃ u ∈ U, bill d w u ≤ bill d w v

def Primes (P d k : ℕ) (U : Set Vector) (v : Vector) :=
  ∀ t : Finset ℕ, t.Nonempty → (∀ i ∈ t, ∃ p, p.Prime ∧ k < p ∧ i = d*p) →
    P.gcd (spanOf id t) = d → ∀ b, ∃ u ∈ U,
      observe id t (spanOf id t) (fun x => u (x%d)) b ≤
        observe id t (spanOf id t) (fun x => v (x%d)) b

theorem squeeze (h : Scaled s a (fun x => E * w x) d B) (v : Vector) :
    base s * (E * bill d w v) ≤ B * bill d (share s a) v ∧
    B * bill d (share s a) v ≤ base s * (E * bill d w v + mass d v) := by
  unfold Scaled at h
  dsimp only at h
  unfold bill mass
  simp only [mul_sum,← sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro x hx
    refine le_trans (le_of_eq ?_) (le_trans (Nat.mul_le_mul_right (v x) (h x (mem_range.mp hx)).1)
      (le_of_eq ?_)) <;> ac_rfl
  apply sum_le_sum
  intro x hx
  refine le_trans (le_of_eq ?_) (le_trans (Nat.mul_le_mul_right (v x) (h x (mem_range.mp hx)).2.le)
    (le_of_eq ?_))
  · ac_rfl
  simp only [add_mul,mul_add,one_mul]
  ac_rfl

theorem integral (hs : 0 < base s) (h : Scaled s a (fun x => E * w x) d B)
    (hv : mass d v < E) (he : bill d (share s a) u ≤ bill d (share s a) v) :
    bill d w u ≤ bill d w v := by
  have hh := Nat.le_of_mul_le_mul_left ((squeeze h u).1.trans
    ((Nat.mul_le_mul_left B he).trans (squeeze h v).2)) hs
  by_contra! h'
  have := Nat.mul_le_mul_left E h'
  rw [Nat.mul_succ] at this
  omega

theorem probes (hp : 0 < P) (hd : d ∣ P) (k : ℕ) (w v : Vector) :
    ∃ t : Finset ℕ, t.Nonempty ∧ (∀ i ∈ t, ∃ p, p.Prime ∧ k < p ∧ i = d*p) ∧
      P.gcd (spanOf id t) = d ∧ ∃ b, ∀ u : Vector,
      observe id t (spanOf id t) (fun x => u (x%d)) b ≤
        observe id t (spanOf id t) (fun x => v (x%d)) b → bill d w u ≤ bill d w v := by
  have hd' := Nat.pos_of_dvd_of_pos hd hp
  let E := mass d v + 1
  let B := (range d).sup (fun x => E * w x) + 1
  obtain ⟨s,a,hs,hn,ha,hg⟩ := color (B := B) (d := d) (fun x => E * w x)
    (fun x hx => Nat.lt_succ_of_le (le_sup (f := fun z => E * w z) (mem_range.mpr hx))) (P+k)
  have hc : P.Coprime (base s) := by
    refine Nat.coprime_prod_right_iff.mpr fun p hp' => ?_
    have hl := (Nat.le_add_right _ _).trans_lt (hs p hp').2
    exact ((hs _ hp').1.coprime_iff_not_dvd.mpr fun h => hl.not_ge (Nat.le_of_dvd hp h)).symm
  refine ⟨s.image (form d),(hn hd').image _,?_,?_,fun i => a (i/d),?_⟩
  · intro i hi
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hi
    exact ⟨p,(hs p hp').1,(Nat.le_add_left _ _).trans_lt (hs p hp').2,form_eq _ (hs _ hp').1⟩
  · rw [intrinsic,period hd' hs (hn hd')]
    exact Packing.period (Nat.gcd_eq_right hd) hc
  intro u hu
  rw [read hd' hs (hn hd') ha,read hd' hs (hn hd') ha] at hu
  exact integral hs.pos hg (Nat.lt_succ_self _) hu

theorem arbitrary {I : Type*} (hd : 0 < d) (h : Linear d U v) (n b : I → ℕ)
    (s : Finset I) (q : ℕ) :
    ∃ u ∈ U, observe n s q (fun x => u (x%d)) b ≤ observe n s q (fun x => v (x%d)) b := by
  obtain ⟨w,hw⟩ := prices_once hd n q 1 (fun _ => s) b
  simp only [sum_range_one] at hw
  obtain ⟨u,hu,hh⟩ := h w
  exact ⟨u,hu,(hw u).trans_le (hh.trans_eq (hw v).symm)⟩

theorem exact (hp : 0 < P) (hd : d ∣ P) : Primes P d k U v ↔ Linear d U v := by
  constructor
  · intro h w
    obtain ⟨t,ht,hl,hg,b,hb⟩ := probes hp hd k w v
    obtain ⟨u,hu,hc⟩ := h _ ht hl hg b
    exact ⟨u,hu,hb u hc⟩
  exact fun h t _ _ _ b => arbitrary (Nat.pos_of_dvd_of_pos hd hp) h id b t _

end
end Frontier.Frozen
