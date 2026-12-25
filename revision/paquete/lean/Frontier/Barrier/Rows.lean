import Frontier.Private
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Indexed by the private factor p. All indices actually used exceed 1. -/
namespace Frontier.Barrier
open Finset
noncomputable section

def row (p : ℕ) := 2 * max p 1
theorem pos (p : ℕ) : 0 < row p := by unfold row; omega
theorem twice {p : ℕ} (hp : 1 < p) : row p = 2*p := by unfold row; omega

structure Independent (s : Finset ℕ) : Prop where
  large : ∀ p ∈ s, 1 < p
  sep : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Nat.Coprime p q

def cut (s : Finset ℕ) (x : ℕ → ℕ) (z : ℕ) := s.filter (fun p => z = x p % 2)
def side (s : Finset ℕ) (q : ℕ) (x : ℕ → ℕ) := cut s x (1 - x q % 2)
def part (s a : Finset ℕ) := ∏ p ∈ s, if p ∈ a then p-1 else p
def total (s a : Finset ℕ) := part s a + part s (s \ a)

variable {s a : Finset ℕ} {q p : ℕ}

theorem even_period (hs : s.Nonempty) : 2 ∣ spanOf row s := by
  obtain ⟨p,hp⟩ := hs
  exact (Nat.dvd_mul_right 2 _).trans (show row p ∣ spanOf row s from dvd_lcm hp)

theorem overlap (h : Independent (insert p s)) (hs : s.Nonempty) (hp : p ∉ s) :
    (spanOf row s).gcd (row p) = 2 := by
  have he : (spanOf row (∅ ∪ s)).gcd (row p) ∣ 2 := by
    refine gcd_union_cap pos (by simp) ?_
    intro q hq
    have hh := h.sep q (mem_insert_of_mem hq) p (mem_insert_self _ _)
      (fun he => hp (he ▸ hq))
    rw [twice (h.large q (mem_insert_of_mem hq)),twice (h.large p (mem_insert_self _ _)),
      Nat.gcd_mul_left,hh.gcd_eq_one,Nat.mul_one]
  rw [empty_union] at he
  exact Nat.dvd_antisymm he (Nat.dvd_gcd (even_period hs) (Nat.dvd_mul_right 2 _))

theorem factors (h : Independent s) (hs : s.Nonempty) (x : ℕ → ℕ) {z : ℕ} (hz : z < 2) :
    profile row s 2 x z = ∏ p ∈ s, if z = x p % 2 then p-1 else p := by
  induction s using Finset.induction_on with
  | empty => exact (not_nonempty_empty hs).elim
  | @insert p s hp ih =>
    have hl := h.large p (mem_insert_self _ _)
    have hd : row p / 2 = p := by rw [twice hl,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    rw [prod_insert hp]
    rcases s.eq_empty_or_nonempty with rfl|hs'
    · rw [prod_empty,Nat.mul_one,insert_empty_eq,profile_one pos p (Nat.dvd_mul_right 2 _),
        unitVec,ite_eq_left hz,hd]
      split <;> rfl
    · have h' : Independent s := ⟨fun i hi => h.large i (mem_insert_of_mem hi),
        fun i hi j hj => h.sep i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)⟩
      have hg := overlap h hs' hp
      have he := private_step pos (even_period hs') p (dvd_of_eq hg) x hz
      dsimp only at he
      rw [hg,Nat.mod_eq_of_lt hz,hd,ih h' hs',Nat.mul_comm] at he
      rw [show insert p s = s ∪ {p} by ext; simp,he]
      split <;> rfl

theorem cut_cost (h : Independent s) (hs : s.Nonempty) (x : ℕ → ℕ)
    {z : ℕ} (hz : z < 2) : profile row s 2 x z = part s (cut s x z) := by
  rw [factors h hs x hz,part]
  exact prod_congr rfl fun p hp => by simp [cut,hp]

theorem cut_complement (s : Finset ℕ) (x : ℕ → ℕ) {z : ℕ} (hz : z < 2) :
    s \ cut s x z = cut s x (1-z) := by
  ext p
  simp only [mem_sdiff,cut,mem_filter]
  by_cases hp : p ∈ s <;> simp [hp]
  omega

theorem clear_eq (h : Independent s) (hs : s.Nonempty) (x : ℕ → ℕ)
    {z : ℕ} (hz : z < 2) : (clear row s x).card = total s (cut s x z) := by
  rw [clear_size,profile_total (by decide : 0 < 2),total,cut_complement _ _ hz,
    ← cut_cost h hs x hz,← cut_cost h hs x (by omega : 1-z < 2)]
  rcases (show z=0 ∨ z=1 by omega) with rfl|rfl <;>
    simp [sum_range_succ, Nat.add_comm]

theorem cost (h : Independent (insert q s)) (x : ℕ → ℕ) :
    (clear row (insert q s) x).card = total (insert q s) (side s q x) := by
  rw [clear_eq h (insert_nonempty _ _) x (by omega : 1-x q%2 < 2)]
  have he : cut (insert q s) x (1-x q%2) = side s q x := by
    rw [side,cut,cut,filter_insert,ite_eq_right (by omega : 1-x q%2 ≠ x q%2)]
  rw [he]

def assignment (a : Finset ℕ) (p : ℕ) := if p ∈ a then 0 else 1

theorem assign (hq : q ∉ s) (ha : a ⊆ s) : side s q (assignment a) = a := by
  have hn : q ∉ a := fun h => hq (ha h)
  ext p
  simp only [side,cut,mem_filter,assignment,ite_eq_right hn]
  by_cases hp : p ∈ a
  · simp [hp,ha hp]
  · simp [hp]

end
end Frontier.Barrier
