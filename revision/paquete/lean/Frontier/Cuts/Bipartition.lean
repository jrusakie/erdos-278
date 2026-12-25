import Frontier.Cuts.Rounding

/-! Translate parity counts into ordinary bipartitions of the
vertex set. All counts still include both orientations. -/
namespace Frontier.Cuts
open Finset Six Compact Peel
open scoped Classical
noncomputable section

variable {r N B : ℕ} {F : Fin r → Fin r → Prop} {n a b : Fin r → ℕ}
variable {i j k : Fin r} {e : Fin r × Fin r}

def edges (F : Fin r → Fin r → Prop) :=
  (univ : Finset (Fin r)).offDiag.filter fun e => F e.1 e.2

def across (F : Fin r → Fin r → Prop) (s : Finset (Fin r)) :=
  ((edges F).filter fun e => ¬(e.1 ∈ s ↔ e.2 ∈ s)).card

def side (a : Fin r → ℕ) := univ.filter fun i => a i % 2 = 0

theorem split (F : Fin r → Fin r → Prop) (a : Fin r → ℕ) :
    uncut F a + across F (side a) = (edges F).card := by
  let P (e : Fin r × Fin r) := e.1 ∈ side a ↔ e.2 ∈ side a
  have he : pending F a = (edges F).filter P := by
    ext ⟨i,j⟩
    simp only [mem_pending,mem_filter,edges,mem_offDiag,mem_univ,true_and,P,side]
    have ht : a i % 2 = a j % 2 ↔ (a i % 2 = 0 ↔ a j % 2 = 0) := by omega
    rw [ht,and_assoc]
  rw [uncut,he]
  exact card_filter_add_card_filter_not P

theorem every (s : Finset (Fin r)) : ∃ a : Fin r → ℕ, side a = s := by
  refine ⟨fun i => if i ∈ s then 0 else 1,?_⟩
  ext i
  by_cases hi : i ∈ s <;> simp [side,hi]

theorem maximum {t : ℕ} (ht : IsLeast (Set.range (uncut F)) t) :
    IsGreatest (Set.range (across F)) ((edges F).card - t) ∧
    ∀ a, uncut F a = t → across F (side a) = (edges F).card - t := by
  have he (a) (ha : uncut F a = t) : across F (side a) = (edges F).card - t := by
    have := split F a
    omega
  obtain ⟨a,ha⟩ := ht.1
  refine ⟨⟨⟨_,he a ha⟩,?_⟩,he⟩
  rintro _ ⟨s,rfl⟩
  obtain ⟨b,rfl⟩ := every s
  have hh : t ≤ uncut F b := ht.2 ⟨_,rfl⟩
  have := split F b
  omega

end
end Frontier.Cuts
