import Frontier.Packing.Integer
import Frontier.Packing.Cover
import Frontier.Probe

/-! Preparation for the induction on the number of unprocessed rows. -/
namespace Frontier.Packing
open Finset
open scoped Classical
noncomputable section
variable {I : Type} {P k D q d m : ℕ} {s g : Finset I} {w : Finset ℕ}
    {n : I → ℕ} {v : Vector} {i : I} {U : Set Vector}

def Answers (d : ℕ) (U : Set Vector) (v : Vector) (n : I → ℕ) (s : Finset I) (q : ℕ) :=
  ∀ b : I → ℕ, ∃ u ∈ U, ∃ f : I → ℕ,
    observe n s q (fun x => u (x%d)) f ≤ observe n s q (fun x => v (x%d)) b

def Far (P d k : ℕ) (U : Set Vector) (v : Vector) :=
  ∀ (I : Type) (n : I → ℕ) (s : Finset I) (q : ℕ), 0 < q → P.gcd q = d →
    (∀ i ∈ s, n i ∣ q) → Set.InjOn n (↑s) → (∀ i ∈ s, k < n i) → Answers d U v n s q

theorem distinct (hq : 0 < q) (hm : 0 < m) (hg : ∀ i ∈ g, n i ∣ q)
    (hi : Set.InjOn n (↑g)) (ht : ∀ t ∈ w, q < t) :
    Set.InjOn (join n m) (↑(g.disjSum w)) := by
  have hh (i : I) (h : i ∈ g) (t : ℕ) (h' : t ∈ w) : n i < m*t :=
    (Nat.le_of_dvd hq (hg i h)).trans_lt ((ht _ h').trans_le (Nat.le_mul_of_pos_left _ hm))
  intro x hx y hy he
  rcases mem_disjSum.mp hx with ⟨i,hi',rfl⟩|⟨t,ht',rfl⟩ <;>
    rcases mem_disjSum.mp hy with ⟨j,hj,rfl⟩|⟨z,hz,rfl⟩
  · exact congrArg Sum.inl (hi hi' hj he)
  · exact (hh _ hi' _ hz).ne he |>.elim
  · exact (hh _ hj _ ht').ne' he |>.elim
  · exact congrArg Sum.inr (Nat.eq_of_mul_eq_mul_left hm he)

theorem legal (hs : ∀ i ∈ s, n i ∣ q) (hm : m ∣ q)
    (hw : ∀ t ∈ w, t ∣ D) : ∀ j ∈ s.disjSum w, join n m j ∣ q*D := by
  intro j hj
  rcases mem_disjSum.mp hj with ⟨i,hi,rfl⟩|⟨t,ht,rfl⟩
  · exact (hs i hi).trans (dvd_mul_right _ _)
  · exact Nat.mul_dvd_mul hm (hw t ht)

theorem large (hm : 0 < m) (hg : ∀ i ∈ g, k < n i)
    (hw : ∀ t ∈ w, k < t) : ∀ j ∈ g.disjSum w, k < join n m j := by
  intro j hj
  rcases mem_disjSum.mp hj with ⟨i,hi,rfl⟩|⟨t,ht,rfl⟩
  · exact hg _ hi
  · exact (hw _ ht).trans_le (Nat.le_mul_of_pos_left _ hm)

theorem period (hg : P.gcd q = d) (hc : P.Coprime D) : P.gcd (q*D) = d := by
  rw [Nat.gcd_comm,hc.symm.gcd_mul_right_cancel,Nat.gcd_comm,hg]

end
end Frontier.Packing
