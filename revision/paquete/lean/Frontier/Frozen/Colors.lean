import Frontier.Frozen.Thin

/-! Simultaneous compression of given weights into disjoint prime blocks. -/
namespace Frontier.Frozen
open Finset
open scoped Classical
noncomputable section
variable {s : Finset ℕ} {a : Vector} {d k B : ℕ}

def share (s : Finset ℕ) (a : Vector) (x : ℕ) := ∏ p ∈ s, if a p = x then p-1 else p

def Scaled (s : Finset ℕ) (a w : Vector) (d B : ℕ) := ∀ x < d,
  w x * base s ≤ B * share s a x ∧ B * share s a x < (w x + 1) * base s

theorem color (w : Vector) (hw : ∀ i < d, w i < B) (k : ℕ) :
    ∃ (s : Finset ℕ) (a : Vector), Large s k ∧ (0 < d → s.Nonempty) ∧
      (∀ i ∈ s, a i < d) ∧ Scaled s a w d B := by
  induction d with
  | zero => exact ⟨∅,fun _ => 0,by simp [Large],by simp,by simp,by simp [Scaled]⟩
  | succ d ih =>
    obtain ⟨s,a,hs,_,ha,hb⟩ := ih (fun i hi => hw i (Nat.lt_succ_of_lt hi))
    obtain ⟨t,ht,hu,hl,hr⟩ := thin (hw d (Nat.lt_succ_self _)) (k + s.sup id)
    have hst : Disjoint s t := by
      refine disjoint_left.mpr fun i hi hi' => ?_
      exact (hu _ hi').2.not_ge ((show i ≤ s.sup id from le_sup (f := id) hi).trans
        (Nat.le_add_left _ _))
    let g (i) := if i ∈ s then a i else d
    have hg₁ (i) (hi : i ∈ s) : g i = a i := ite_eq_left hi
    have hg₂ (i) (hi : i ∈ t) : g i = d :=
      ite_eq_right (fun hs' => disjoint_left.mp hst hs' hi)
    refine ⟨s ∪ t,g,?_,fun _ => ht.mono (subset_union_right),?_,?_⟩
    · intro p hp
      rcases mem_union.mp hp with hi|hi
      · exact hs _ hi
      exact ⟨(hu _ hi).1,(Nat.le_add_right _ _).trans_lt (hu _ hi).2⟩
    · intro i hi
      rcases mem_union.mp hi with hi|hi
      · rw [hg₁ i hi]
        exact Nat.lt_succ_of_lt (ha i hi)
      rw [hg₂ i hi]
      exact Nat.lt_succ_self _
    intro x hx
    have he : base (s ∪ t) = base s * base t := prod_union hst
    have hf : share (s ∪ t) g x = share s g x * share t g x := prod_union hst
    rw [he,hf]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with hx|rfl
    · have h₁ : share s g x = share s a x := prod_congr rfl fun i hi => by rw [hg₁ i hi]
      have h₂ : share t g x = base t :=
        prod_congr rfl fun i hi => by rw [hg₂ i hi,ite_eq_right hx.ne']
      rw [h₁,h₂,← mul_assoc,← mul_assoc,← mul_assoc]
      exact ⟨Nat.mul_le_mul_right _ (hb x hx).1,Nat.mul_lt_mul_of_pos_right (hb x hx).2 hu.pos⟩
    · have h₁ : share s g x = base s :=
        prod_congr rfl fun i hi => by rw [hg₁ i hi,ite_eq_right (ha i hi).ne]
      have h₂ : share t g x = cut t :=
        prod_congr rfl fun i hi => by rw [hg₂ i hi,ite_eq_left rfl]
      rw [h₁,h₂,mul_left_comm B,mul_left_comm (w x),mul_left_comm (w x+1)]
      exact ⟨Nat.mul_le_mul_left _ hl,Nat.mul_lt_mul_of_pos_left hr hs.pos⟩

end
end Frontier.Frozen
