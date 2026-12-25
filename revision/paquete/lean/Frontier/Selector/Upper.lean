import Frontier.Selector.Shape

/-! A construction. Selecting test t forces X_t to zero and one slot
of each label to zero. This suffices for an upper bound on the holes. -/
namespace Frontier.Grid.Scheme
open Finset
open scoped Classical
noncomputable section

variable (F : Scheme)

def reference : F.Label where
  ink := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun j => j.val.2))
  tile := Sum.elim (fun u => F.cells u.1.val (fun _ => u.2.val+1) (fun _ _ => 0))
    (Sum.elim (fun u => F.cells 0 (fun _ => 0) (fun _ _ => u.2.2.val+1))
      (fun _ _ => 0))

theorem ink_lt {d : ℕ} (hd : 0 < d) (hV : Legal d F.V) (i : F.Row) :
    F.reference.ink i < d := by
  rcases i with u|u|j
  · exact hd
  · exact hd
  · exact (hV _ j.property).2.trans_le (Nat.le_of_dvd hd (hV _ j.property).1)

theorem tile_lt (hm : 0 < F.m) (hq : 0 < F.q) (i : F.Row) (c : F.Col) :
    F.reference.tile i c < F.sizes c := by
  rcases i with ⟨t,l⟩|⟨t,j,l⟩|j <;> rcases c with ⟨⟩|a|⟨u,v⟩ <;>
    simp only [reference,sizes,cells,Sum.elim_inl,Sum.elim_inr] <;> omega

def standard : F.Sets := fun i => range (F.sizes i)

def upperBox (t : F.Idx) :=
  Fintype.piFinset (F.cells ({t.val} : Finset ℕ)
    (fun i => if i = t then {0} else range F.q)
    (fun j c => if c = F.link t j then {0} else range (F.r + 1)))

theorem upper_card (t : F.Idx) : (F.upperBox t).card = F.factor F.q (F.r+1) := by
  rw [upperBox,product, card_singleton,one_mul]
  have hx (i : F.Idx) : (if i = t then ({0} : Finset ℕ) else range F.q).card =
      (if i = t then 1 else F.q) := by split <;> simp
  have hb (j : F.Key) :
      (if true = F.link t j then ({0} : Finset ℕ) else range (F.r+1)).card *
      (if false = F.link t j then ({0} : Finset ℕ) else range (F.r+1)).card = F.r+1 := by
    cases F.link t j <;> simp
  simp only [hx,hb,one_fixed,prod_const,card_univ,Key,Fintype.card_coe,factor]

theorem upper_entry {y : ℕ} {z : F.Word} (hz : z ∈ F.board.kept F.standard F.reference y)
    (hT : ∀ t < F.m, F.T t ⊆ F.V) :
    ∃ t : F.Idx, Miss (F.T t.val) Prod.snd y ∧ z ∈ F.upperBox t := by
  obtain ⟨hd,hz⟩ := mem_filter.mp hz
  have h (i : F.Col) : z i < F.sizes i :=
    mem_range.mp (Fintype.mem_piFinset.mp hd i)
  obtain ⟨hg,he,ht⟩ := (F.safe _ _ _).mp hz
  let t : F.Idx := ⟨z F.S, h F.S⟩
  have hx : z (F.X t) = 0 := by
    by_contra hn
    have hu : z (F.X t) < F.q := h _
    let l : Fin (F.q-1) := ⟨z (F.X t) - 1, by omega⟩
    exact hg t l rfl (show z (F.X t) = (z (F.X t) - 1) + 1 from by omega)
  have hb (j : F.Key) : z (F.B j (F.link t j)) = 0 := by
    by_contra hn
    let i := F.B j (F.link t j)
    have hu : z i < F.r + 1 := h _
    let l : Fin F.r := ⟨z i - 1, by unfold i at *; omega⟩
    exact he t j l hx (show z i = z i - 1 + 1 from by unfold i; omega)
  refine ⟨t,?_,?_⟩
  · intro j hj hy
    let k : F.Key := ⟨j,hT t.val t.isLt hj⟩
    have hl : F.link t k = true := decide_eq_true hj
    have hv := hb k
    rw [hl] at hv
    exact ht k hy hv
  · rw [upperBox, mem_cells]
    refine ⟨mem_singleton_self _,?_,?_⟩
    · intro i
      split
      · next hij => subst i; exact mem_singleton.mpr hx
      · exact mem_range.mpr (h _)
    · intro j c
      split
      · next hc => subst c; exact mem_singleton.mpr (hb _)
      · exact mem_range.mpr (h _)

theorem upper (hT : ∀ t < F.m, F.T t ⊆ F.V) (d : ℕ) (v : Vector) :
    F.board.cost d v F.standard F.reference ≤
      F.factor F.q (F.r + 1) * invoice d v Prod.snd F.m F.T := by
  rw [F.sum_tests, mul_sum]
  apply sum_le_sum
  intro y _
  let Y := fun t : F.Idx => if Miss (F.T t.val) Prod.snd y then F.upperBox t else ∅
  have hs : F.board.kept F.standard F.reference y ⊆ univ.biUnion Y := by
    intro z hz
    obtain ⟨t,ht,hz'⟩ := F.upper_entry hz hT
    exact mem_biUnion.mpr ⟨t,mem_univ _,by simpa only [Y,ite_eq_left ht] using hz'⟩
  apply le_trans (Nat.mul_le_mul_left _ ((card_le_card hs).trans card_biUnion_le))
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro t _
  unfold Y
  split <;> simp [upper_card,Nat.mul_comm]

end
end Frontier.Grid.Scheme
