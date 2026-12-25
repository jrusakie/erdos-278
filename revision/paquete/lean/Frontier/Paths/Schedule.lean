import Frontier.Paths.Response

/-! A finite generator of all path tests. This version can
take exponential time. The width algorithm need not generate them. -/
namespace Frontier.Paths
open Finset Peel Conflict
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c x y : I → ℕ} {S T U V W : Finset I}
variable {E F H K : Edges I} {i j k u v : I} {d e f : ℕ}

def direct (n : I → ℕ) (E : Edges I) (i j : I) :=
  if Arc E i j then {Sieve.edge n i j} else (∅ : Finset ℕ)

def rounds (n : I → ℕ) (E : Edges I) : ℕ → Finset I → I → I → Finset ℕ
  | 0,_,i,j => direct n E i j
  | t+1,U,i,j =>
    direct n E i j ∪ U.biUnion fun k =>
      if Arc E i k then (rounds n E t (U.erase k) k j).image (Nat.gcd (Sieve.edge n i k))
      else ∅

theorem mem_direct :
    d ∈ direct n E i j ↔ Arc E i j ∧ Sieve.edge n i j = d := by
  by_cases hh : Arc E i j <;> simp [direct,hh,eq_comm]

theorem schedule {t : ℕ} (ht : U.card ≤ t) (hi : i ∉ U) (hj : j ∉ U) (he : i ≠ j) :
    d ∈ rounds n E t U i j ↔ ∃ T ⊆ U, Segment n E i j T d := by
  induction t generalizing U i d with
  | zero =>
    rw [rounds,mem_direct]
    constructor
    · rintro ⟨ha,rfl⟩
      exact ⟨_,empty_subset _,.one ha he⟩
    rintro ⟨T,hu,hp⟩
    cases hp with
    | one ha _ => exact ⟨ha,rfl⟩
    | cons =>
      have hh := (insert_subset_iff.mp hu).1
      have := card_pos.mpr (show U.Nonempty from ⟨_,hh⟩)
      omega
  | succ t ih =>
    rw [rounds,mem_union,mem_direct]
    have hk (k) (hu : k ∈ U) (f : ℕ) :
        f ∈ rounds n E t (U.erase k) k j ↔ ∃ V ⊆ U.erase k, Segment n E k j V f := by
      exact ih (by rw [card_erase_of_mem hu]; omega) (notMem_erase _ _)
        (fun h => hj (mem_of_mem_erase h)) (fun h => hj (h ▸ hu))
    constructor
    · rintro (⟨ha,rfl⟩|hh)
      · exact ⟨_,empty_subset _,.one ha he⟩
      obtain ⟨k,hu,hk'⟩ := mem_biUnion.mp hh
      split at hk'
      next ha =>
        obtain ⟨f,hf,rfl⟩ := mem_image.mp hk'
        obtain ⟨V,hv,hp⟩ := (hk k hu f).mp hf
        have hl := hv.trans (erase_subset _ _)
        exact ⟨_,insert_subset hu hl,.cons ha hp (fun h => hi (h.symm ▸ hu)) he
          (fun h => hi (hl h))⟩
      exact (notMem_empty _ hk').elim
    rintro ⟨T,hu,hp⟩
    cases hp with
    | one ha _ => exact Or.inl ⟨ha,rfl⟩
    | @cons _ k _ V f ha hp _ _ _ =>
      obtain ⟨hl,hv⟩ := insert_subset_iff.mp hu
      refine Or.inr (mem_biUnion.mpr ⟨k,hl,?_⟩)
      rw [ite_eq_left ha]
      refine mem_image.mpr ⟨f,(hk k hl f).mpr ⟨V,?_,hp⟩,rfl⟩
      exact fun _ hh => mem_erase.mpr ⟨fun he => hp.ends.2.1 (he ▸ hh),hv hh⟩

end
end Frontier.Paths
