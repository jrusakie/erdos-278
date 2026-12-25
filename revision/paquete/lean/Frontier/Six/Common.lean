import Frontier.Six.Density
import Frontier.Six.Seats

/-! No parity assumption is needed for the ordinary maximum
when there is one more row than the common pairwise gcd. -/
namespace Frontier.Six
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {m : ℕ} {n a b x y : I → ℕ}
variable {S T U V : Finset I} {i j u v : I} {B : Finset (Finset I)} {C : List (I → ℕ)}
open Filter CongruenceCovering
variable {g : ℕ}

def peak (n : I → ℕ) (i j : I) := i ≠ j ∧ ∀ u v, u ≠ v → pair n u v ≤ pair n i j

theorem peak_exists (hg : 0 < g) (hs : Fintype.card I = g+1) (n : I → ℕ) :
    ∃ i j, peak n i j := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
  obtain ⟨j,he⟩ := Fintype.exists_ne_of_one_lt_card (α:=I) (by omega) i
  obtain ⟨⟨u,v⟩,hp,hh⟩ := exists_max_image (univ : Finset I).offDiag
    (fun z => pair n z.1 z.2)
    ⟨(j,i),mem_offDiag.mpr ⟨mem_univ _,mem_univ _,he⟩⟩
  exact ⟨u,v,(mem_offDiag.mp hp).2.2,fun r s hv =>
    hh (r,s) (mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hv⟩)⟩

theorem common_bound (hg : 0 < g) (hs : Fintype.card I = g+1)
    (hc : ∀ u v, u ≠ v → (n u).gcd (n v) = g) (hp : peak n i j) :
    inevitable n (pair n i j) := by
  intro a
  obtain ⟨u,_,v,_,he,hh⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [card_range,card_univ,hs]; omega : (range g).card < (univ : Finset I).card)
    (fun u _ => mem_range.mpr (Nat.mod_lt (a u) hg))
  exact ⟨u,v,he,by rwa [Meets,hc u v he,Nat.ModEq],hp.2 u v he⟩

theorem common_labels (hg : 0 < g) (hs : Fintype.card I = g+1)
    (hn : ∀ u, 0 < n u) (hc : ∀ u v, u ≠ v → (n u).gcd (n v) = g) (he : i ≠ j) :
    (∀ u, place univ i j u < n u) ∧ Only n (place univ i j) i j ∧ Meets n (place univ i j) i j := by
  have ht (u) : place univ i j u < g := by
    rw [place,ite_eq_left (mem_univ _)]
    have hh := number_lt (identify_mem (mem_univ i) he (mem_univ u))
    rwa [card_erase_of_mem (mem_univ j),card_univ,hs,Nat.add_sub_cancel] at hh
  refine ⟨fun u => (ht _).trans_le ?_,?_,?_⟩
  · obtain ⟨v,hv⟩ := Fintype.exists_ne_of_one_lt_card (α:=I) (by omega) u
    rw [← hc u v hv.symm]
    exact Nat.le_of_dvd (hn _) (Nat.gcd_dvd_left _ _)
  · intro u v huv hm
    rw [Meets,hc u v huv] at hm
    exact place_inj (mem_univ _) he huv (iff_of_true (mem_univ _) (mem_univ _))
      (hm.eq_of_lt_of_lt (ht u) (ht v))
  simp [Meets,place,identify,he,Nat.ModEq]

theorem common_price (hg : 0 < g) (hs : Fintype.card I = g+1)
    (hn : ∀ u, 0 < n u) (hc : ∀ u v, u ≠ v → (n u).gcd (n v) = g) (hp : peak n i j) :
    IsGreatest {δ : ℝ | ∃ b : I → ℤ, HasNatDensity {x : ℕ | Covered n b x} δ}
      (cap n (pair n i j)) ∧
    (∀ u, place univ i j u < n u) ∧
    HasNatDensity {x : ℕ | Covered n (fun u => (place univ i j u : ℤ)) x} (cap n (pair n i j)) ∧
    (∀ a : I → ℤ, HasNatDensity {x : ℕ | Covered n a x} (cap n (pair n i j)) ↔
      ∃ u v, peak n u v ∧ Only n (reduce n a) u v) := by
  have hi := common_bound hg hs hc hp
  obtain ⟨hl,ho,_⟩ := common_labels hg hs hn hc hp.1
  obtain ⟨_,hk,hf⟩ := certificate hn hi
  refine ⟨hk.mpr ⟨_,_,hp.1,rfl,hits_all.mp ⟨_,ho⟩⟩,hl,?_,?_⟩
  · rw [← (paid hn hi _).2.mpr ⟨i,j,hp.1,rfl,ho⟩]
    exact actual hn _
  intro a
  rw [hf]
  constructor
  · rintro ⟨u,v,he,hh,hq⟩
    exact ⟨u,v,⟨he,by rw [hh]; exact hp.2⟩,hq⟩
  rintro ⟨u,v,hd,hq⟩
  exact ⟨u,v,hd.1,le_antisymm (hp.2 u v hd.1) (hd.2 i j hp.1),hq⟩

end
end Frontier.Six
