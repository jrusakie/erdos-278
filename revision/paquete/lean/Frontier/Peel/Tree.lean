import Frontier.Peel.Stage

/-! A search tree on residual pairs, with an explicit length bound
including repeated placements. No score is used in growing it. -/
namespace Frontier.Peel
open Finset
open scoped Classical
noncomputable section

def fuel (r : ℕ) (l : List Stage) := (l.map (slots r)).sum

def weight (l : List Stage) := (l.map radix).prod

def PlanOk (T r : ℕ) (l : List Stage) := ∀ c ∈ l, valid T r c

theorem weight_pos {T r : ℕ} {l : List Stage} (hl : PlanOk T r l) : 0 < weight l := by
  induction l with
  | nil => exact Nat.one_pos
  | cons c l ih =>
    exact Nat.mul_pos (radix_pos (hl c List.mem_cons_self))
      (ih fun _ h => hl _ (List.mem_cons_of_mem _ h))

variable {I : Type*} [Fintype I]

def rank (i : I) := (Fintype.equivFin I i).val

def join (q d : ℕ) (a b : I → ℕ) := fun i => pack q d (a i) (b i)

def tree : List Stage → Edges I → (I → ℕ) → ℕ → List (I → ℕ)
  | [], _, _, _ => [rank]
  | c::l, G, n, q =>
    (options G n c).toList.flatMap fun a =>
      (tree l (remain G n (radix c) a) (rest n (radix c)) (q / radix c)).map
        (join q (radix c) a)

variable {G : Edges I} {T r : ℕ} {a n : I → ℕ} {c : Stage} {l : List Stage}

theorem residual_budget (hT : 0 < T) (hG : Simple G) (hc : valid T r c)
    (ha : a ∈ options G n c) :
    charge G n c + (remain G n (radix c) a).card / T ≤
    G.card / T + slots (Fintype.card I) c := by
  have hh := local_cost hG hc ha
  have hv := Nat.div_mul_le_self (remain G n (radix c) a).card T
  rw [Nat.mul_comm T,Nat.mul_comm T] at hh
  rw [← Nat.add_mul_div_right G.card _ hT, Nat.le_div_iff_mul_le hT,Nat.add_mul]
  exact (Nat.add_le_add_left hv _).trans hh

theorem flat_bound {α β : Type*} {f : α → List β} {s : List α} {m : ℕ}
    (h : ∀ i ∈ s, (f i).length ≤ m) : (s.flatMap f).length ≤ s.length * m := by
  induction s with
  | nil => simp
  | cons x s ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx))) (h _ List.mem_cons_self)

theorem tree_bound (hT : 0 < T) (hl : PlanOk T (Fintype.card I) l)
    (hG : Simple G) (n : I → ℕ) (q : ℕ) :
    (tree l G n q).length ≤ (Fintype.card I + 1)^(G.card/T + fuel (Fintype.card I) l) := by
  induction l generalizing G n q with
  | nil => exact Nat.one_le_pow _ _ (Nat.succ_pos _)
  | cons c l ih =>
    let r := Fintype.card I
    let B := G.card/T + fuel r (c::l)
    have hc := hl c List.mem_cons_self
    have ht : PlanOk T r l := fun _ h => hl _ (List.mem_cons_of_mem _ h)
    have he : B = G.card/T + slots r c + fuel r l := by
      simp only [B,fuel,List.map_cons,List.sum_cons,add_assoc]
    have hn0 : charge G n c ≤ B := by
      cases c with
      | block p k =>
        rw [he,charge,slots]
        exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
      | digit p =>
        have hp := (show p.Prime ∧ _ from hc).1
        obtain ⟨b,hb,_⟩ := digit_cover hG hp n (a := fun _ => 0) (fun _ => hp.pos)
        have hu := residual_budget hT hG hc (a := b) (n := n) hb
        rw [he]
        exact le_trans (Nat.le_add_right _ _) (hu.trans (Nat.le_add_right _ _))
    rw [tree]
    apply le_trans (flat_bound (m := (r+1)^(B - charge G n c)) ?_)
    · rw [length_toList]
      apply (Nat.mul_le_mul_right _ (options_size hc G n)).trans
      rw [← pow_add,Nat.add_sub_of_le hn0]
    intro a ha
    rw [List.length_map]
    apply (ih ht (simpler hG _ _ _) _ _).trans
    apply Nat.pow_le_pow_right (Nat.succ_pos _)
    have hu := residual_budget hT hG hc (mem_toList.mp ha)
    rw [he]
    change _ + fuel r l ≤ G.card/T + slots r c + fuel r l - _
    unfold r at *
    omega

end
end Frontier.Peel
