import Frontier.Maximum
import Frontier.Examples.Marks

/-! Binding the analytic inequalities and concrete labels to the FC
answer. A checker need only evaluate the two proposed placements. -/
namespace Frontier.Parity
open Finset Points CongruenceCovering Erdos278
open scoped Classical

theorem on_subtype (S : Cells) : period (fun i : ↥S => i.val) = S.lcm id := by
  apply Nat.dvd_antisymm
  · exact lcm_dvd fun i _ => (dvd_lcm i.property)
  · exact lcm_dvd fun i hi => (dvd_lcm (f := fun i : ↥S => i.val) (mem_univ ⟨i,hi⟩))

theorem cardinal {S : Cells} {L : ℕ} (hL : S.lcm id = L)
    {G : (ℕ → ℕ) → Cells} (hG : ∀ a x, x ∈ G a ↔ x < L ∧ avoids id S a x)
    (a : ℕ → ℕ) :
    profile (fun i : ↥S => i.val) univ 1 (fun i => a i.val) 0 = (G a).card := by
  rw [scalar_count,show spanOf (fun i : ↥S => i.val) univ = L from (on_subtype S).trans hL]
  have he : G a = (range L).filter (avoids id S a) := by
    ext x; rw [hG, mem_filter, mem_range]
  rw [he,card_filter]
  apply sum_congr rfl
  intro x _
  unfold free
  apply if_congr _ rfl rfl
  simp [avoids]

theorem exact_result {S : Cells} {L h : ℕ} (hs : ∀ i ∈ S, 0 < i)
    (hL : S.lcm id = L) {G : (ℕ → ℕ) → Cells}
    (hG : ∀ a x, x ∈ G a ↔ x < L ∧ avoids id S a x)
    (hmin : ∀ a, h ≤ (G a).card) {b : ℕ → ℕ} (hw : (G b).card = h) :
    erdos_278.parts.i.answer S = ((L-h : ℕ) : ℝ) / L ∧
    HasNatDensity {x : ℕ | Covered (fun i : ↥S => i.val) (fun i => (b i.val : ℤ)) x}
      (erdos_278.parts.i.answer S) := by
  let n := fun i : ↥S => i.val
  have hn : ∀ i, 0 < n i := fun i => hs _ i.property
  have he : period n = L := (on_subtype _).trans hL
  obtain ⟨hm,hc⟩ := root_optimal hn (canonical S) (canonical_valid S)
  rw [canonical_rows] at hm hc
  have hu : holes n (canonical S) ≤ (G b).card :=
    (hc (fun i => b i.val)).trans_eq (cardinal hL hG b)
  let a := fun x => if hx : x ∈ S then witness n (canonical S) ⟨x,hx⟩ else 0
  have hwa : (fun i : ↥S => a i.val) = witness n (canonical S) := by
    funext i
    exact dite_eq_left i.property
  have hl := cardinal hL hG a
  rw [hwa,hm] at hl
  have hh : holes n (canonical S) = h :=
    le_antisymm (hu.trans_eq hw) (hl.symm ▸ hmin a)
  have heq : erdos_278.parts.i.answer S = ((L-h : ℕ) : ℝ) / L := by
    change ((period n - holes n (canonical S) : ℕ) : ℝ) / period n = _
    rw [he,hh]
  refine ⟨heq,?_⟩
  have hb := lift_complement n (fun i => b i.val)
  rw [cardinal hL hG,hw,he] at hb
  have hd := limits hn (fun i => (b i.val : ℤ))
  rw [dens,Nat.eq_sub_of_add_eq hb,he] at hd
  rw [heq]
  exact hd

theorem certified_A :
    erdos_278.parts.i.answer A = (62 : ℝ)/72 ∧
    HasNatDensity {x : ℕ | Covered (fun i : ↥A => i.val) (fun i => (labelsA i.val : ℤ)) x}
      (erdos_278.parts.i.answer A) := by
  have he := exact_result (S := A) (L := 72) (by simp [A]) (by decide +kernel)
    memA at_least_ten marksA
  norm_num at he ⊢
  exact he

theorem certified_B :
    erdos_278.parts.i.answer B = (71 : ℝ)/72 ∧
    HasNatDensity {x : ℕ | Covered (fun i : ↥B => i.val) (fun i => (labelsB i.val : ℤ)) x}
      (erdos_278.parts.i.answer B) := by
  have he := exact_result (S := B) (L := 72) (b := labelsB) (by simp [B]) (by decide +kernel)
    memB at_least_one (by rw [marksB,card_singleton])
  norm_num at he ⊢
  exact he

end Frontier.Parity
