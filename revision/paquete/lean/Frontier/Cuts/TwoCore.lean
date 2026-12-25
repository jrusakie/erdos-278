import Frontier.Cuts.Input

/-! On the encoded instances the preprocessed graph is exactly
the two-core of the given graph. -/
namespace Frontier.Cuts
open Finset Six Compact Peel
open scoped Classical
noncomputable section

variable {r N B : ℕ} {F : Fin r → Fin r → Prop} {n a b : Fin r → ℕ}
variable {i j k : Fin r} {e : Fin r × Fin r}
open Sieve
variable {G : Edges (Fin r)} {q : Fin r × Fin r → ℕ}

def Dense (G : Edges (Fin r)) :=
  ∀ i j, (i,j) ∈ G → 2 ≤ (near G i).card

theorem mem_edges : (i,j) ∈ edges F ↔ i ≠ j ∧ F i j := by simp [edges]

theorem survives (h : Model F n N B) (hG : Simple G) (hg : G ⊆ edges F) (hd : Dense G) :
    G ⊆ net n := by
  have hh (i j) (he : (i,j) ∈ G) : edge n i j = 2 := h.edge i j
    (mem_edges.mp (hg he)).1 (mem_edges.mp (hg he)).2
  apply (Sieve.stable h.live).2.2 _ (hg.trans (filter_subset _ _))
  rintro ⟨i,d⟩ _
  refine Subset.antisymm (shrink _ _ _) ?_
  by_cases hs : safe n G i d
  · rw [show step n G (i,d) = Sieve.erase n G i d from ite_eq_left hs]
    have hv (j) (he : (i,j) ∈ G) : 2 ∣ d := by
      by_contra ht
      have ha : loose n G i d = near G i := by
        ext k
        rw [mem_loose,mem_near]
        exact ⟨And.left,fun he => ⟨he,by rwa [hh _ _ he]⟩⟩
      have hu := hs j (ha.symm ▸ (mem_near.mpr he))
      rw [ha,hh _ _ he] at hu
      exact hu.not_ge ((Nat.div_le_self _ _).trans (hd i j he))
    rintro ⟨u,v⟩ he
    refine Sieve.mem_erase.mpr ⟨he,?_⟩
    intro ht
    rw [hh _ _ he]
    rcases ht with rfl|rfl
    · exact hv _ he
    exact hv _ (hG _ _ he).2
  exact (ite_eq_right hs : step n G (i,d) = G).symm.subset

theorem retained (h : Model F n N B) (hg : net n ⊆ edges F) : Dense (net n) := by
  intro i j he
  have hh : edge n i j = 2 := h.edge i j (mem_edges.mp (hg he)).1 (mem_edges.mp (hg he)).2
  have hi : i ∈ users n (net n) 2 0 :=
    user.mpr ⟨j,mem_high.mpr ⟨he,Nat.prime_two.factorization_pos_of_dvd
      (edge_pos h.live i j).ne' (dvd_of_eq hh.symm)⟩⟩
  have ht := (level_count h.live le_rfl (stable h.live).2.1 Nat.prime_two hi).1
  exact ht.trans (card_le_card fun _ hv => mem_near.mpr (mem_high.mp hv).1)

theorem avoid (hq : Scale.Supply (floorSize r) q) (hf : ∀ i j, F i j → F j i)
    (hi : i ≤ j) (he : (i,j) ∈ net (shift (seed F q))) : F i j := by
  by_contra ht
  have hn := (construct hq hf).1.live
  have hu := limited hn le_rfl (stable hn).2.1 he
  have hj := ((stable hn).1 _ _ he).1
  rw [edge,gcd_shift (distinct hq F) hj,Fintype.card_fin] at hu
  have hl : q (i,j) ∣ seed F q i :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem _ (by simp [factors,hi,ht])) _
  have hr : q (i,j) ∣ seed F q j :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem _ (by simp [factors,hi,ht])) _
  have hh := small (hq.prime _) ((Nat.dvd_gcd hl hr).trans hu)
  exact (hq.lower _).not_ge (hh.trans ((by omega : r ≤ 2*r).trans (floor_bounds r).2.2))

end
end Frontier.Cuts
