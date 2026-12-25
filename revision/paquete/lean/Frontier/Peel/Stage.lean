import Frontier.Peel.Layout
import Frontier.Peel.Residual

/-! A stage either processes all requested levels of a prime by
endpoints, or charges one digit to previously unresolved pairs. -/
namespace Frontier.Peel
open Finset
open scoped Classical
noncomputable section

inductive Stage where
  | block (p k : ℕ)
  | digit (p : ℕ)

def radix : Stage → ℕ
  | .block p k => p^k
  | .digit p => p

def valid (T r : ℕ) : Stage → Prop
  | .block p _ => p.Prime
  | .digit p => p.Prime ∧ T < p ∧ p ≤ r

def slots (r : ℕ) : Stage → ℕ
  | .block _ _ => 2*r
  | .digit _ => 0

variable {I : Type*}

def depth (n : I → ℕ) (p k : ℕ) := fun i => min ((n i).factorization p) k

variable [Fintype I]

def options (G : Edges I) (n : I → ℕ) : Stage → Finset (I → ℕ)
  | .block p k => columns p k (depth n p k)
  | .digit p => choices (active G n p) p

def charge (G : Edges I) (n : I → ℕ) : Stage → ℕ
  | .block _ _ => 2 * Fintype.card I
  | .digit p => (heavy (active G n p) p).card

variable {G : Edges I} {T r : ℕ} {a n : I → ℕ} {c : Stage}

theorem radix_pos (hc : valid T r c) : 0 < radix c := by
  cases c with
  | block p k => exact Nat.pow_pos (show p.Prime from hc).pos
  | digit p => exact (show p.Prime ∧ _ from hc).1.pos

theorem options_cover (hG : Simple G) (hn : ∀ i, 0 < n i) (hc : valid T r c)
    (ha : Bounded (radix c) a) :
    ∃ b ∈ options G n c, remain G n (radix c) b ⊆ remain G n (radix c) a := by
  cases c with
  | digit p =>
    exact digit_cover hG (show p.Prime ∧ _ from hc).1 n ha
  | block p k =>
    have hp : p.Prime := hc
    obtain ⟨b,hb,he⟩ := columns_cover hp.pos (k:=k) (d:=depth n p k)
      (fun i => min_le_right _ _) a
    refine ⟨b,hb,?_⟩
    rintro ⟨i,j⟩ h
    rw [mem_remain,radix,common_power hp (hn i) (hn j)] at h ⊢
    exact ⟨h.1,he i j h.2⟩

theorem options_size (hc : valid T (Fintype.card I) c) (G : Edges I) (n : I → ℕ) :
    (options G n c).card ≤ (Fintype.card I + 1)^charge G n c := by
  cases c with
  | digit p =>
    have hl := (show p.Prime ∧ T < p ∧ p ≤ Fintype.card I from hc).2.2
    exact (choices_size _ _).trans (Nat.pow_le_pow_left (Nat.le_succ_of_le hl) _)
  | block p k =>
    exact (columns_size _ _ _).trans (Nat.pow_le_pow_left (Nat.le_succ _) _)

theorem local_cost (hG : Simple G) (hc : valid T r c) (ha : a ∈ options G n c) :
    T * charge G n c + (remain G n (radix c) a).card ≤
      G.card + T * slots (Fintype.card I) c := by
  cases c with
  | block p k =>
    rw [charge,slots,add_comm]
    exact Nat.add_le_add_right (card_le_card (filter_subset _ _)) _
  | digit p =>
    obtain ⟨hp,hl,_⟩ := (show p.Prime ∧ T < p ∧ p ≤ r from hc)
    rw [slots,mul_zero,add_zero]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ (show T ≤ p-1 by omega)) _).trans
      (spent hG hp ha)

end
end Frontier.Peel
