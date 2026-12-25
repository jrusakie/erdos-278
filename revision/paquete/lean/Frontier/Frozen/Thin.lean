import Frontier.Distinct.Euler

/-! Any one-sided interval of positive length inside the unit interval
contains the free fraction of a family of arbitrarily large primes. -/
namespace Frontier.Frozen
open Finset
open scoped Classical
noncomputable section

def base (s : Finset ℕ) := ∏ p ∈ s, p
def cut (s : Finset ℕ) := ∏ p ∈ s, (p-1)
def Large (s : Finset ℕ) (k : ℕ) := ∀ p ∈ s, p.Prime ∧ k < p

theorem Large.pos {s : Finset ℕ} {k : ℕ} (h : Large s k) : 0 < base s :=
  prod_pos fun _ hp => (h _ hp).1.pos

theorem thin {B t : ℕ} (ht : t < B) (k : ℕ) :
    ∃ s : Finset ℕ, s.Nonempty ∧ Large s k ∧
      t * base s ≤ B * cut s ∧ B * cut s < (t+1) * base s := by
  obtain ⟨w,hw,hb⟩ := Detection.batch (k+B) B
  have hex : ∃ s : Finset ℕ, Large s (k+B) ∧ B * cut s < (t+1) * base s :=
    ⟨w,hw,hb.trans_le (Nat.le_mul_of_pos_left _ (Nat.succ_pos t))⟩
  let R (m : ℕ) := ∃ s : Finset ℕ, s.card = m ∧ Large s (k+B) ∧ B * cut s < (t+1) * base s
  have hp : ∃ m, R m := by
    obtain ⟨s,h⟩ := hex
    exact ⟨s.card,s,rfl,h⟩
  obtain ⟨s,hs,hg,he⟩ := Nat.find_spec hp
  have hn : s.Nonempty := by
    by_contra! h
    simp [h,base,cut] at he
    omega
  refine ⟨s,hn,fun p h => ⟨(hg p h).1,(Nat.le_add_right _ _).trans_lt (hg p h).2⟩,?_,he⟩
  obtain ⟨p,hp'⟩ := hn
  let u := s.erase p
  have hu : Large u (k+B) := fun q h => hg q (mem_of_mem_erase h)
  have hlo : (t+1)*base u ≤ B*cut u := by
    by_contra! hh
    have := Nat.find_min' hp (show R u.card from ⟨u,rfl,hu,hh⟩)
    rw [← hs] at this
    exact (card_erase_lt_of_mem hp').not_ge this
  have ha : base s = base u * p := (prod_erase_mul _ _ hp').symm
  have hc : cut s = cut u * (p-1) := (prod_erase_mul _ _ hp').symm
  have hm : t*p ≤ (t+1)*(p-1) := by
    have := (hg _ hp').2
    rw [Nat.add_mul,one_mul,Nat.mul_sub,Nat.mul_one]
    omega
  rw [ha,hc,← mul_assoc,← mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_right _ hlo)
  simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_right (base u) hm

end
end Frontier.Frozen
