import Frontier.Distinct.Gains
import Frontier.Distinct

/-! Any comparison against distinct arithmetic tails implies a
lexicographic test on the private grid. The rank of the selector and
the evenness of the initial period play no role here. -/
namespace Frontier.Detection
open Finset Grid Labels
open scoped Classical
noncomputable section

variable {P d : ℕ} {u v : Vector}

theorem testing (hP : 0 < P) (hd : d ∣ P) (h : DistinctTailLe P d {u} v) :
    Lex P d u v := by
  intro C _ _ p hp h₂ B hB a ha
  have hq := size_pos hp.pos
  have hd' := Nat.pos_of_dvd_of_pos hd hP
  obtain ⟨F,hf⟩ := Tuning.tune B hP hp.pos (B.rows.card * (mass d u * size p))
  obtain ⟨e,he,hsmall⟩ := Binary.codes B.rows
  obtain ⟨c,hc⟩ := planned_fits hP hd hp h₂ ha e hf
  obtain ⟨u₁,hu,b,hb⟩ := h (C ⊕ Atom) (B.moduli d p F) B.items (volume p d * F.M)
    (Nat.mul_pos (hp.volume_pos hd') hf.pos) (hf.shared hp hd) (divides hB hf)
    (distinct hP hp h₂ hd hB hf) (foreign hp h₂ hf) c
  change u₁ = u at hu
  subst u₁
  let W := Labels.read d p b
  let X := planned a e
  have hw : W.fits d p F b := read_fits _ _ _ _
  rw [Labels.exact hw hP hp hd hB hf,Labels.exact hc hP hp hd hB hf] at hb
  have ht : ∀ i, W.digit i < p i := fun i => Nat.mod_lt _ (hp.pos i)
  have heq : X.Apart B F :=
    avoids_overlap he (fun j hj => (hsmall _ hj).trans hf.many) hf _
  have hx : ∀ i, X.digit i < p i := hp.pos
  have ha₀ : F.M * total d p W.base u ≤ W.objective B F d p u + W.charges B F d p u :=
    (account ht B F _ _).1
  have ha₁ : X.objective B F d p v + X.charges B F d p v = F.M * total d p a v :=
    (account hx B F _ _).2 heq
  have ha₂ : F.M * total d p W.base u + X.charges B F d p v ≤
      F.M * total d p a v + W.charges B F d p u := by
    change W.objective B F d p u ≤ X.objective B F d p v at hb
    omega
  have h₃ : F.M * B.score d p a v Prod.snd ≤
      F.r * (F.A+size p) * X.charges B F d p v := by
    rw [Panel.score,charges,mul_sum,mul_sum]
    exact sum_le_sum fun _ hj => bill_ge h₂ hf _ _ _ _ hj
  have h₄ : F.r * F.A * W.charges B F d p u ≤ F.M * B.score d p W.base u W.ink := by
    rw [Panel.score,charges,mul_sum,mul_sum]
    exact sum_le_sum fun _ hj => bill_le ht hf _ _ hj
  refine ⟨W.base,W.ink,fun _ => Nat.mod_lt _ hd',?_⟩
  exact Tuning.lexical hf.pos hq (Nat.zero_lt_of_lt hf.two)
    ((Nat.mul_le_mul_right _ (B.score_le _ _ _ _ _)).trans_lt hf.large) h₃ h₄ ha₂

theorem total_le (hP : 0 < P) (hd : d ∣ P) (h : DistinctTailLe P d {u} v) :
    mass d u ≤ mass d v := by
  obtain ⟨u₁,hu,b,hb⟩ := h Unit (fun _ => 1) ∅ d (Nat.pos_of_dvd_of_pos hd hP)
    (Nat.gcd_eq_right hd) (by simp) (by simp) (by simp) (fun _ => 0)
  change u₁ = u at hu
  subst u₁
  rw [mass,mass]
  simp only [observe,avoids,notMem_empty,false_implies,implies_true,ite_true] at hb
  exact le_trans (sum_congr rfl fun y hy => congrArg u (Nat.mod_eq_of_lt (mem_range.mp hy)).symm).le
    (hb.trans_eq (sum_congr rfl fun y hy => congrArg v (Nat.mod_eq_of_lt (mem_range.mp hy))))

variable {C : Type} [DecidableEq C] [Fintype C] {p a b : C → ℕ}

theorem Lex.minimum (h : Lex P d u v) (hp : Fresh P p) (h₂ : ∀ i, 1 < p i)
    (ho : Optimal d p b u) (ha : Range d a) : total d p b u ≤ total d p a v := by
  obtain ⟨c,_,hc,he,_⟩ := h C p hp h₂ ⟨∅,fun _ => ∅⟩
    (by simp [Panel.Valid, Legal]) a ha
  exact (ho.2 c hc).trans he

theorem Lex.recover (h : Lex P d u v) (k : Lex P d v u) (hp : Fresh P p)
    (h₂ : ∀ i, 1 < p i) (ho : Optimal d p a v) {B : Panel C} (hB : B.Valid d) :
    ∃ c b, Optimal d p c u ∧ total d p c u = total d p a v ∧
      B.score d p a v Prod.snd ≤ B.score d p c u b := by
  obtain ⟨c,b,hc,he,ht⟩ := h C p hp h₂ _ hB a ho.1
  have hy := le_antisymm he (k.minimum hp h₂ ho hc)
  exact ⟨c,b,⟨hc,fun w hw => he.trans (k.minimum hp h₂ ho hw)⟩,hy,ht hy⟩

end
end Frontier.Detection
