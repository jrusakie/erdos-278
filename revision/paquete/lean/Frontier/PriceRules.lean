import Frontier.Prices
import Mathlib.Data.Fintype.EquivFin

/-! Composition rules for price comparisons. Several tests may present
different subsets of the same exterior rows. The new placement is made once. -/

namespace Frontier
open Finset
open scoped Classical
noncomputable section

def remark (φ : Ink) (j : Atom) : Atom := (j.1, φ j % j.1)

theorem legal_remark {T : Test} {d : ℕ} (h : Legal d T) (φ : Ink) :
    Legal d (T.image (remark φ)) := by
  intro j hj
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
  exact ⟨(h k hk).1, Nat.mod_lt _ (Nat.zero_le _ |>.trans_lt (h k hk).2)⟩

theorem response_remark (d : ℕ) (u : Vector) (φ ψ : Ink) (T : Test) :
    response d u ψ (T.image (remark φ)) = response d u (ψ ∘ remark φ) T := by
  unfold response
  apply sum_congr rfl
  intro y _
  apply if_congr _ rfl rfl
  unfold Miss
  simp only [forall_mem_image]
  exact ⟨fun h j hj => @h j hj, fun h j hj => h j hj⟩

theorem response_base (d : ℕ) (u : Vector) (φ : Ink) (T : Test) :
    response d u Prod.snd (T.image (remark φ)) = response d u φ T := by
  rw [response_remark]
  apply sum_congr rfl
  intro y _
  apply if_congr _ rfl rfl
  simp [Miss, remark, Nat.ModEq]

variable {U W : Set Vector} {d : ℕ} {v : Vector}

theorem PriceLe.refl (h : v ∈ U) : PriceLe d U v :=
  fun _ _ _ => ⟨v,h,Prod.snd,le_rfl⟩

theorem PriceLe.trans (h : PriceLe d U v) (k : ∀ u ∈ U, PriceLe d W u) :
    PriceLe d W v := by
  intro m T hT
  obtain ⟨u,hu,φ,hφ⟩ := h m T hT
  obtain ⟨w,hw,ψ,hψ⟩ := k _ hu m (fun z => (T z).image (remark φ))
    (fun z hz => legal_remark (hT z hz) φ)
  refine ⟨w,hw,ψ ∘ remark φ,le_trans ?_ hφ⟩
  unfold invoice at hψ
  simp only [response_base] at hψ
  simp only [response_remark] at hψ
  exact hψ

theorem PriceLe.scalar {v : Vector} (h : PriceLe 1 U v) : ∃ u ∈ U, u 0 ≤ v 0 := by
  obtain ⟨u,hu,φ,hφ⟩ := h 1 (fun _ => ∅) (by simp [Legal])
  exact ⟨u,hu,by simpa [invoice,response,Miss] using hφ⟩

theorem PriceLe.family {J : Type*} (h : PriceLe d U v) (s : Finset J)
    (T : J → Test) (hT : ∀ j ∈ s, Legal d (T j)) :
    ∃ u ∈ U, ∃ φ : Ink, ∑ j ∈ s, response d u φ (T j) ≤
      ∑ j ∈ s, response d v Prod.snd (T j) := by
  let m := Fintype.card ↥s
  let e := Fintype.equivFin ↥s
  let S : ℕ → Test := fun z => if hz : z < m then T (e.symm ⟨z,hz⟩) else ∅
  have he (w : Vector) (φ : Ink) :
      ∑ j ∈ s, response d w φ (T j) = invoice d w φ m S := by
    refine sum_bij' (fun j hj => (e ⟨j,hj⟩).val)
      (fun z hz => (e.symm ⟨z,mem_range.mp hz⟩).val)
      (fun _ _ => mem_range.mpr (Fin.isLt _)) (fun _ _ => Subtype.property _) ?_ ?_ ?_
    · intro a ha
      simp
    · intro b hb
      simp
    · intro a ha
      have hx : (e ⟨a,ha⟩).val < m := Fin.isLt _
      simp only [S, dite_eq_left hx, Fin.eta, Equiv.symm_apply_apply]
  obtain ⟨u,hu,φ,hφ⟩ := h m S (fun z hz => by
    rw [show S z = T (e.symm ⟨z,hz⟩) from dite_eq_left hz]
    exact hT _ (Subtype.property _))
  exact ⟨u,hu,φ,by rw [he, he]; exact hφ⟩

variable {I : Type*}

/-- Recolour just the low entries, using one map for all the rows in t. -/
def Moved (n : I → ℕ) (t : Finset I) (q d : ℕ) (b b' : I → ℕ) :=
  ∃ (c : I → ℕ) (φ : Ink), ∀ i ∈ t,
    c i < q / d ∧ pack q d (b i % d) (c i) = b i % q ∧
    b' i = repaint n q d b c φ i

theorem PriceLe.many (h : PriceLe d U v)
    {q : ℕ} (hq : 0 < q) (hd : d ∣ q)
    {n : I → ℕ} (t : Finset I) (m : ℕ) (s : ℕ → Finset I)
    (hn : ∀ j < m, ∀ i ∈ s j, n i ∣ q) (b : I → ℕ) :
    ∃ u ∈ U, ∃ b' : I → ℕ, Moved n t q d b b' ∧
      (∑ j ∈ range m, observe n (s j) q (fun x => u (x % d)) b') ≤
      ∑ j ∈ range m, observe n (s j) q (fun x => v (x % d)) b := by
  choose c hc hc' using fun i => pack_repr hq hd (b i)
  obtain ⟨u,hu,φ,hφ⟩ := h.family (range m ×ˢ range (q/d))
    (fun p => active n (s p.1) d b c p.2)
    (fun z _ => legal_active n _ (Nat.pos_of_dvd_of_pos hd hq) b c _)
  refine ⟨u,hu,repaint n q d b c φ,⟨c,φ,fun i _ => ⟨hc i,hc' i,rfl⟩⟩,?_⟩
  rw [sum_product, sum_product] at hφ
  apply le_of_eq_of_le _ (le_trans hφ _)
  · apply sum_congr rfl
    intro j hj
    exact price_identity hq hd (hn j (mem_range.mp hj)) b c φ u
  · apply le_of_eq
    apply sum_congr rfl
    intro j hj
    exact (base_price hq hd (hn j (mem_range.mp hj)) b c hc' v).symm

end
end Frontier
