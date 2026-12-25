import Frontier.Balance.Budget

/-! The integer N protects previous corrections. The primes used in
the preparatory batches are protected separately by their colour. -/
namespace Frontier.Balance
open Finset
open scoped Classical
noncomputable section
open Barrier Reserve

structure Allowed (k B : ℕ) (s : Finset ℕ) : Prop where
  indep : Independent s
  fresh : ∀ p ∈ s, k < p ∧ p.Coprime B

structure Loaded (R : ℕ → Prop) (k B N : ℕ) (s : Finset ℕ) : Prop extends Allowed k B s where
  pos : 0 < N
  div : B ∣ N
  uses : ∀ p ∈ s, p ∣ N ∨ (p.Prime ∧ R p)

variable {s : Finset ℕ} {R : ℕ → Prop} {k B N q : ℕ}

theorem Loaded.coprime (h : Loaded R k B N s) (hq : Clean R N q) :
    ∀ p ∈ s, q.Coprime p := by
  intro p hp
  rcases h.uses p hp with ht|⟨ht,hr⟩
  · exact hq.1.of_dvd_right ht
  exact hq.2 p ht hr

theorem Loaded.new (h : Loaded R k B N s) (hq : Clean R N q) : q ∉ s := by
  intro hq'
  have he := h.coprime hq q hq'
  rw [Nat.Coprime,Nat.gcd_self] at he
  exact (h.indep.large q hq').ne he.symm

theorem Loaded.add (h : Loaded R k B N s) (hk : 1 ≤ k) (hq : Clean R N q) (hl : k < q) :
    Loaded R k B (N*q) (insert q s) := by
  have hh := h.coprime hq
  refine ⟨⟨⟨?_,?_⟩,?_⟩,mul_pos h.pos (by omega),h.div.trans (dvd_mul_right _ _),?_⟩
  · intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · exact hk.trans_lt hl
    exact h.indep.large p hp
  · intro p hp r hr hn
    rcases mem_insert.mp hp with rfl|hps <;> rcases mem_insert.mp hr with rfl|hrs
    · exact (hn rfl).elim
    · exact hh _ hrs
    · exact (hh _ hps).symm
    · exact h.indep.sep p hps r hrs hn
  · intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · exact ⟨hl,hq.1.of_dvd_right h.div⟩
    exact h.fresh p hp
  intro p hp
  rcases mem_insert.mp hp with rfl|hp
  · exact .inl (dvd_mul_left _ _)
  exact (h.uses p hp).imp_left (fun ht => ht.trans (dvd_mul_right _ _))

theorem prepare (hb : 0 < B) (h : ∀ p ∈ s, Nat.Prime p ∧ k < p ∧ B < p ∧ R p) :
    Loaded R k B B s := by
  refine ⟨⟨⟨fun p hp => (h p hp).1.one_lt,?_⟩,?_⟩,hb,dvd_refl _,
    fun p hp => .inr ⟨(h p hp).1,(h p hp).2.2.2⟩⟩
  · exact fun p hp q hq hn => (Nat.coprime_primes (h p hp).1 (h q hq).1).mpr hn
  intro p hp
  obtain ⟨hh,hk,hl,_⟩ := h p hp
  exact ⟨hk,hh.coprime_iff_not_dvd.mpr fun hd => hl.not_ge (Nat.le_of_dvd hb hd)⟩

end
end Frontier.Balance
