import Frontier.Six.Components

/-! Every edge inside the larger side belongs to an obstruction.
Dropping the reversed orientation avoids using a duplicate edge. -/
namespace Frontier.Six
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {m : ℕ} {n a b x y : I → ℕ}
variable {S T U V : Finset I} {i j u v : I} {B : Finset (Finset I)} {C : List (I → ℕ)}
open Conflict

theorem cannot (h : Shape m n) (hs : S.card = m+1) (i j : I) :
    ¬Possible (rest n 2) (S.offDiag.erase (j,i)) := by
  rintro ⟨a,ha⟩
  have hh : (range m).card < S.card := by rw [card_range,hs]; omega
  obtain ⟨u,hu,v,hv,he,hf⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hh
    (fun u _ => mem_range.mpr (Nat.mod_lt (a u) h.positive))
  have ht (x y : I) (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (hg : a x ≡ a y [MOD m]) :
      (x,y) = (j,i) := by
    by_contra ht
    apply ha _ (mem_erase.mpr ⟨ht,mem_offDiag.mpr ⟨hx,hy,hne⟩⟩)
    rw [Peel.mem_graph,residue h hne]
    exact hg
  have hk := (ht u v hu hv he hf).trans (ht v u hv hu he.symm hf.symm).symm
  exact he (Prod.mk.inj hk).1

theorem essential (h : Shape m n) (hs : S.card = m+1)
    (hi : i ∈ S) (hj : j ∈ S) (he : i ≠ j) :
    (i,j) ∈ core (rest n 2) S.offDiag := by
  obtain ⟨C,hC,hc⟩ := circuit (cannot h hs i j)
  refine inside hc (hC.trans (erase_subset _ _)) ?_
  by_contra ht
  apply hc.1
  refine ⟨place S i j,?_⟩
  rintro ⟨u,v⟩ huv hg
  obtain ⟨hne,hp⟩ := mem_erase.mp (hC huv)
  obtain ⟨hu,hv,he'⟩ := mem_offDiag.mp hp
  rw [Peel.mem_graph,residue h he'] at hg
  have hf := hg.eq_of_lt_of_lt (place_lt h hs hi hj he _) (place_lt h hs hi hj he _)
  rcases place_inj hi he he' (iff_of_true hu hv) hf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ht huv
  exact hne rfl

theorem lower_key (h : Shape m n) (x : I → ℕ) :
    (major m x).offDiag ⊆ key n 2 x := by
  rw [key_eq h.pos]
  rintro ⟨i,j⟩ hu
  obtain ⟨hi,hj,he⟩ := mem_offDiag.mp hu
  have hp := h.positive
  obtain ⟨S,hS,hs,hc⟩ := exists_subsuperset_card_eq
    (show ({i,j} : Finset I) ⊆ major m x from
      insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩)
    (by rw [card_pair he]; omega : ({i,j} : Finset I).card ≤ m+1) (big h x)
  have ht : S.offDiag ⊆ state n 2 x := by
    rintro ⟨u,v⟩ hv
    obtain ⟨hu',hv',he'⟩ := mem_offDiag.mp hv
    exact (in_state h).mpr ⟨he',iff_of_true (hs hu') (hs hv')⟩
  exact Conflict.mono _ ht (essential h hc (hS (mem_insert_self _ _)) (hS (mem_insert_of_mem (mem_singleton_self _))) he)

theorem clique (h : Shape m n) (x : I → ℕ) :
    key n 2 x = (major m x).offDiag := Subset.antisymm (upper_key h x) (lower_key h x)

theorem replacement (h : Shape m n) :
    Replaces n 2 x y ↔ major m x ⊆ major m y := by
  rw [Conflict.criterion h.pos (by decide),clique h,clique h]
  constructor
  · intro hs i hi
    have hh := big h x
    have hm := h.positive
    have hc := card_erase_add_one hi
    obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < ((major m x).erase i).card)
    obtain ⟨he,hj⟩ := mem_erase.mp hj
    have ht : (i,j) ∈ (major m x).offDiag := mem_offDiag.mpr ⟨hi,hj,he.symm⟩
    exact (mem_offDiag.mp (hs ht)).1
  intro hs
  rintro ⟨i,j⟩ he
  obtain ⟨hi,hj,hh⟩ := mem_offDiag.mp he
  exact mem_offDiag.mpr ⟨hs hi,hs hj,hh⟩

end
end Frontier.Six
