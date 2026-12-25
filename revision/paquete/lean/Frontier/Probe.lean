import Frontier.Prices

/-! Restrictions on the probes used to prove necessity. -/
namespace Frontier

/-- Only probes with odd period are needed when P is odd. -/
def ProbeLe (P d : ℕ) (U : Set Vector) (v : Vector) :=
  ∀ (I : Type) (n : I → ℕ) (s : Finset I) (q : ℕ), 0 < q → P.gcd q = d →
    (P.Coprime 2 → q.Coprime 2) →
    (∀ i ∈ s, n i ∣ q) → ∀ b : I → ℕ,
    ∃ u ∈ U, ∃ b' : I → ℕ,
      observe n s q (fun x => u (x % d)) b' ≤ observe n s q (fun x => v (x % d)) b

/-- Distinct exterior moduli, none dividing P. In particular none is
equal to a modulus of the initial block. -/
def DistinctTailLe (P d : ℕ) (U : Set Vector) (v : Vector) :=
  ∀ (I : Type) (n : I → ℕ) (s : Finset I) (q : ℕ), 0 < q → P.gcd q = d →
    (∀ i ∈ s, n i ∣ q) → Set.InjOn n (↑s) → (∀ i ∈ s, ¬ n i ∣ P) →
    ∀ b : I → ℕ, ∃ u ∈ U, ∃ b' : I → ℕ,
      observe n s q (fun x => u (x % d)) b' ≤ observe n s q (fun x => v (x % d)) b

theorem TailLe.probe {P d : ℕ} {U : Set Vector} {v : Vector} (h : TailLe P d U v) :
    ProbeLe P d U v := fun I n s q hq hg _ => h I n s q hq hg

theorem TailLe.distinct {P d : ℕ} {U : Set Vector} {v : Vector} (h : TailLe P d U v) :
    DistinctTailLe P d U v := fun I n s q hq hg hn _ _ => h I n s q hq hg hn

end Frontier
