import Frontier.Board

/-! A selector for a list of m price tests. One private coordinate S,
one X per test and two B coordinates per possible label. Exactly one
of the two B coordinates is incident to each test. -/

namespace Frontier.Grid
open Finset
open scoped Classical
noncomputable section

structure Scheme where
  m : ℕ
  V : Test
  T : ℕ → Test
  q : ℕ
  r : ℕ

namespace Scheme
variable (F : Scheme)

abbrev Key := ↥F.V
abbrev Idx := Fin F.m
abbrev Col := Unit ⊕ F.Idx ⊕ (F.Key × Bool)
abbrev Row := F.Idx × Fin (F.q - 1) ⊕ (F.Idx × F.Key × Fin F.r) ⊕ F.Key
abbrev Label := Marks F.Col F.Row
abbrev Word := F.Col → ℕ
abbrev Sets := F.Col → Finset ℕ

def S : F.Col := .inl ()
def X (t : F.Idx) : F.Col := .inr (.inl t)
def B (j : F.Key) (c : Bool) : F.Col := .inr (.inr (j,c))

def link (t : F.Idx) (j : F.Key) : Bool := decide (j.val ∈ F.T t.val)

def gate (t : F.Idx) (l : Fin (F.q - 1)) : F.Row := .inl (t,l)
def edge (t : F.Idx) (j : F.Key) (l : Fin F.r) : F.Row := .inr (.inl (t,j,l))
def tip (j : F.Key) : F.Row := .inr (.inr j)

def cells {α : Type} (s : α) (x : F.Idx → α) (b : F.Key → Bool → α) : F.Col → α :=
  Sum.elim (fun _ => s) (Sum.elim x (fun u => b u.1 u.2))

def sizes : F.Word := F.cells F.m (fun _ => F.q) (fun _ _ => F.r+1)

def board : Board F.Col F.Row where
  rows := univ
  shared := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (fun j => j.val.1))
  cols := Sum.elim (fun u => {F.S, F.X u.1})
    (Sum.elim (fun u => {F.X u.1,F.B u.2.1 (F.link u.1 u.2.1)}) (fun j => {F.B j true}))

theorem fits {d : ℕ} (hV : Legal d F.V) : F.board.Fits d := by
  rintro (u|u|j) _
  · exact one_dvd _
  · exact one_dvd _
  · exact (hV _ j.property).1

theorem safe (a : F.Label) (y : ℕ) (z : F.Word) :
    F.board.Safe a y z ↔
      (∀ t l, z F.S = a.tile (F.gate t l) F.S →
        z (F.X t) ≠ a.tile (F.gate t l) (F.X t)) ∧
      (∀ t j l, z (F.X t) = a.tile (F.edge t j l) (F.X t) →
        z (F.B j (F.link t j)) ≠ a.tile (F.edge t j l) (F.B j (F.link t j))) ∧
      (∀ j, y ≡ a.ink (F.tip j) [MOD j.val.1] →
        z (F.B j true) ≠ a.tile (F.tip j) (F.B j true)) := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro t l hs hx
      apply h (F.gate t l) (mem_univ _) Nat.modEq_one
      simpa only [board, gate, Sum.elim_inl, forall_mem_insert, mem_singleton,forall_eq] using And.intro hs hx
    · intro t j l hx hb
      apply h (F.edge t j l) (mem_univ _) Nat.modEq_one
      simpa only [board, edge, Sum.elim_inr, Sum.elim_inl, forall_mem_insert, mem_singleton,forall_eq] using And.intro hx hb
    · intro j hy hb
      apply h (F.tip j) (mem_univ _) hy
      simpa only [board,tip,Sum.elim_inr,mem_singleton,forall_eq] using hb
  · rintro ⟨hg,he,ht⟩ (⟨t,l⟩|⟨t,j,l⟩|j) _ hy hz
    · exact hg t l (hz _ (mem_insert_self _ _))
        (hz _ (mem_insert_of_mem (mem_singleton_self _)))
    · exact he t j l (hz _ (mem_insert_self _ _))
        (hz _ (mem_insert_of_mem (mem_singleton_self _)))
    · exact ht j hy (hz _ (mem_singleton_self _))

theorem mem_cells {s : Finset ℕ} {x : F.Idx → Finset ℕ} {b : F.Key → Bool → Finset ℕ}
    (z : F.Word) : z ∈ Fintype.piFinset (F.cells s x b) ↔
      z F.S ∈ s ∧ (∀ t, z (F.X t) ∈ x t) ∧ (∀ j c, z (F.B j c) ∈ b j c) := by
  rw [Fintype.mem_piFinset]
  constructor
  · intro h
    exact ⟨h F.S, fun t => h (F.X t), fun j c => h (F.B j c)⟩
  · rintro ⟨hs,hx,hb⟩ (⟨⟩|t|⟨j,c⟩)
    · exact hs
    · exact hx t
    · exact hb j c

theorem product (s : Finset ℕ) (x : F.Idx → Finset ℕ) (b : F.Key → Bool → Finset ℕ) :
    (Fintype.piFinset (F.cells s x b)).card =
    s.card * ((∏ t, (x t).card) * ∏ j, (b j true).card * (b j false).card) := by
  rw [Fintype.card_piFinset,Fintype.prod_sum_type,Fintype.prod_sum_type,
    Fintype.prod_prod_type]
  simp [cells]

def factor (q b : ℕ) := q ^ (F.m - 1) * b ^ F.V.card

theorem one_fixed (t : F.Idx) (N : ℕ) :
    (∏ i : F.Idx, if i = t then 1 else N) = N ^ (F.m-1) := by
  rw [← prod_erase_mul _ _ (mem_univ t), ite_eq_left rfl, mul_one]
  rw [prod_congr rfl (g := fun _ => N) (fun i hi => ite_eq_right (mem_erase.mp hi).1)]
  simp [Idx,card_erase_of_mem]

theorem sum_tests (d : ℕ) (v : Vector) (φ : Ink) :
    invoice d v φ F.m F.T =
      ∑ y ∈ range d, ∑ t : F.Idx, if Miss (F.T t.val) φ y then v y else 0 := by
  unfold invoice response
  rw [← Fin.sum_univ_eq_sum_range, sum_comm]

end Scheme
end
end Frontier.Grid
