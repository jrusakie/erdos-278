import Frontier.Bags.Build

/-! Count every list in the bottom-up pass, before any optional
removal of duplicate patterns. The displayed constant is deliberately
loose. No machine cost model is assumed. -/
namespace Frontier.Bags
open Finset Sieve
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c : I → ℕ} {S A B U V : Finset I}
variable {F K : Finset (Finset I)} {i j : I} {d r p q t h w : ℕ}
open Frontier.Bags.Tree
variable {T L R : Tree I} {G : Peel.Edges I}
variable [Fintype I] {l : List I}

def rows (n : I → ℕ) (r h : ℕ) : Tree I → ℕ
  | tip S F => (grid n r h (tip S F)).length
  | join S L R => (grid n r h (join S L R)).length + rows n r h L + rows n r h R

def work (n : I → ℕ) (T : Tree I) :=
  rows n (2*width T) (depthBound (Fintype.card I) (width T)) T

def budget (r w : ℕ) := (2*r+1) * (factor w * (r+1))

theorem bottom_up (n : I → ℕ) (ht : Small w T) :
    rows n (2*w) (depthBound (Fintype.card I) w) T ≤ nodes T * (factor w * (Fintype.card I+1)) := by
  induction T with
  | tip S F =>
    rw [rows,nodes,one_mul]
    exact linear_table n ht
  | join S L R hl hr =>
    rw [rows,nodes,add_mul,add_mul,one_mul]
    have hh := Nat.add_le_add (Nat.add_le_add (linear_table n ht) (hl ht.2.1)) (hr ht.2.2)
    exact hh.trans_eq (by ring)

theorem entries (n : I → ℕ) (hl : l.Nodup) (hu : l.toFinset = univ) :
    work n (plan n l) ≤ budget (Fintype.card I) (induced (net n) l) := by
  have hh := bottom_up n ((sized (plan n l) (width (plan n l))).mpr le_rfl)
  obtain ⟨_,hw,hc⟩ := ready n hl hu
  rw [work,budget,← hw,← hc]
  exact hh

theorem ordered (hn : ∀ i, 0 < n i) (hl : l.Nodup) (hu : l.toFinset = univ) :
    let T := plan n l
    Ready n T ∧ width T = induced (net n) l ∧ nodes T = 2*Fintype.card I+1 ∧
    work n T ≤ budget (Fintype.card I) (induced (net n) l) ∧
    (∀ a, count n a ≤ volume n T) ∧
    count n (fun i => (output n T i : ℤ)) = volume n T ∧ (∀ i, output n T i < n i) := by
  obtain ⟨ht,hw,hc⟩ := ready n hl hu
  exact ⟨ht,hw,hc,entries n hl hu,bound hn ht,covered hn ht,(witness hn ht).1⟩

end
end Frontier.Bags
