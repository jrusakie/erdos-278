import Frontier.BoxCRT
import Frontier.Relabel
import Frontier.Probe
import Mathlib.Tactic.Ring

/-! A base row d pᵢ marks one private letter on each chosen fibre.
A second row can inspect several of these coordinates at once. The
restored weight includes their full sizes. The cost of fixing their
letters has to be compensated separately in the arithmetic construction. -/
namespace Frontier.Detection
open Finset Grid
open scoped Classical
noncomputable section

variable {C : Type} [DecidableEq C] [Fintype C]

def size (p : C → ℕ) := ∏ i, p i
def piece (p : C → ℕ) (s : Finset C) := ∏ i ∈ s, p i

def letter (p a : C → ℕ) (y : ℕ) (i : C) := if a i = y then p i - 1 else p i

def weight (p a : C → ℕ) (y : ℕ) := ∏ i, letter p a y i

def restored (p a : C → ℕ) (y : ℕ) (s : Finset C) :=
  ∏ i, if i ∈ s then p i else letter p a y i

def load (p a : C → ℕ) (v : Vector) (y : ℕ) := v y * weight p a y
def total (d : ℕ) (p a : C → ℕ) (v : Vector) := ∑ y ∈ range d, load p a v y

def Range (d : ℕ) (a : C → ℕ) := ∀ i, a i < d

def Optimal (d : ℕ) (p a : C → ℕ) (v : Vector) :=
  Range d a ∧ ∀ b, Range d b → total d p a v ≤ total d p b v

structure Panel (C : Type) where
  rows : Test
  watch : Atom → Finset C

namespace Panel
variable (B : Panel C)
def Valid (d : ℕ) :=
  Legal d B.rows ∧ (∀ j ∈ B.rows, (B.watch j).Nonempty) ∧
  ∀ j ∈ B.rows, ∀ k ∈ B.rows, j.1 = k.1 → j ≠ k → Disjoint (B.watch j) (B.watch k)

def part (d : ℕ) (p a : C → ℕ) (v : Vector) (b : Ink) (j : Atom) :=
  ∑ y ∈ range d, if y ≡ b j [MOD j.1] then v y * restored p a y (B.watch j) else 0

def score (d : ℕ) (p a : C → ℕ) (v : Vector) (b : Ink) :=
  ∑ j ∈ B.rows, B.part d p a v b j

end Panel

variable {P d : ℕ} {p a : C → ℕ} {v u : Vector}

omit [DecidableEq C] in
theorem optimum (hd : 0 < d) (p : C → ℕ) (v : Vector) : ∃ a, Optimal d p a v := by
  let S := Fintype.piFinset (fun _ : C => range d)
  have he (a : C → ℕ) : a ∈ S ↔ Range d a := by
    simp [S, Fintype.mem_piFinset, Range]
  obtain ⟨a,ha,ho⟩ := exists_min_image S (fun a => total d p a v)
    ⟨fun _ => 0,(he _).mpr (fun _ => hd)⟩
  exact ⟨a,(he _).mp ha,fun b hb => ho b ((he b).mpr hb)⟩

omit [DecidableEq C] in
theorem size_pos (hp : ∀ i, 0 < p i) : 0 < size p :=
  Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr (fun i _ => (hp i).ne'))

omit [DecidableEq C] [Fintype C] in
theorem piece_pos (hp : ∀ i, 0 < p i) (s : Finset C) : 0 < piece p s :=
  Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr (fun i _ => (hp i).ne'))

omit [DecidableEq C] in
theorem piece_dvd (p : C → ℕ) (s : Finset C) : piece p s ∣ size p :=
  prod_dvd_prod_of_subset _ _ _ (subset_univ _)

omit [DecidableEq C] [Fintype C] in
theorem piece_away (hp : Fresh P p) (s : Finset C) : P.Coprime (piece p s) :=
  Nat.Coprime.prod_right (fun i _ => hp.away i)

omit [DecidableEq C] [Fintype C] in
theorem letter_le (p a : C → ℕ) (y : ℕ) (i : C) : letter p a y i ≤ p i := by
  unfold letter
  split <;> omega

omit [DecidableEq C] [Fintype C] in
theorem letter_pos (hp : ∀ i, 1 < p i) (a : C → ℕ) (y : ℕ) (i : C) : 0 < letter p a y i := by
  have := hp i
  unfold letter
  split <;> omega

theorem restored_le (p a : C → ℕ) (y : ℕ) (s : Finset C) : restored p a y s ≤ size p := by
  apply prod_le_prod
  intro i _
  split
  · exact le_rfl
  · exact letter_le _ _ _ _

theorem restored_eq (p a : C → ℕ) (y : ℕ) {s : Finset C}
    (h : ∀ i, a i = y → i ∈ s) : restored p a y s = size p := by
  apply prod_congr rfl
  intro i _
  unfold letter
  split
  · rfl
  next hn => rw [ite_eq_right (fun hi => hn (h i hi))]

theorem restored_imp (hp : ∀ i, 1 < p i) {y : ℕ} {s : Finset C}
    (h : restored p a y s = size p) (i : C) (hi : a i = y) : i ∈ s := by
  by_contra ht
  let g (j : C) := if j ∈ s then p j else letter p a y j
  have he : g i = p i - 1 := by simp [g,ht,letter,hi]
  have hl : ∏ j ∈ univ.erase i, g j ≤ ∏ j ∈ univ.erase i, p j := by
    apply prod_le_prod
    intro j _
    unfold g
    split
    · exact le_rfl
    · exact letter_le _ _ _ _
  have hh : ∏ j ∈ univ.erase i, 1 ≤ ∏ j ∈ univ.erase i, p j :=
    prod_le_prod (fun j _ => (hp j).le)
  simp only [prod_const_one] at hh
  change ∏ j, g j = ∏ j, p j at h
  rw [← prod_erase_mul _ g (mem_univ i),← prod_erase_mul _ p (mem_univ i),he] at h
  exact (ne_of_lt ((Nat.mul_le_mul_right _ hl).trans_lt
    (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (Nat.zero_lt_of_lt (hp i)) Nat.one_pos) hh))) h

theorem Panel.part_le (B : Panel C) (d : ℕ) (p a : C → ℕ) (v : Vector) (b : Ink) (j : Atom) :
    B.part d p a v b j ≤ mass d v * size p := by
  rw [mass, sum_mul]
  apply sum_le_sum
  intro y _
  split
  · exact Nat.mul_le_mul_left _ (restored_le _ _ _ _)
  · exact Nat.zero_le _

theorem Panel.score_le (B : Panel C) (d : ℕ) (p a : C → ℕ) (v : Vector) (b : Ink) :
    B.score d p a v b ≤ B.rows.card * (mass d v * size p) := by
  simpa only [smul_eq_mul,score] using sum_le_card_nsmul B.rows _ _
    (fun j _ => B.part_le d p a v b j)

def Lex (P d : ℕ) (u v : Vector) :=
  ∀ (C : Type) [DecidableEq C] [Fintype C] (p : C → ℕ), Fresh P p → (∀ i, 1 < p i) →
    ∀ B : Panel C, B.Valid d → ∀ a, Range d a →
      ∃ c b, Range d c ∧ total d p c u ≤ total d p a v ∧
        (total d p c u = total d p a v → B.score d p a v Prod.snd ≤ B.score d p c u b)

end
end Frontier.Detection
