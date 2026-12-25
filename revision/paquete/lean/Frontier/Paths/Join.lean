import Frontier.Paths.Segment

/-! Connectivity at a common divisor. When joining paths, cut
off loops so no repeated vertex enters the separator test. -/
namespace Frontier.Paths
open Finset Peel Conflict
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c x y : I → ℕ} {S T U V W : Finset I}
variable {E F H K : Edges I} {i j k u v : I} {d e f : ℕ}

theorem Arc.link (ha : Arc E i j) (hd : d ∣ Sieve.edge n i j) : Link n E U d i j := by
  by_cases h : i=j
  · exact Or.inl h
  exact Or.inr ⟨∅,empty_subset _,_,.one ha h,hd⟩

theorem Segment.suffix (h : Segment n E i j T e) (ht : T ⊆ U) (hd : d ∣ e)
    (hu : u ∈ T) : Link n E U d u j := by
  induction h with
  | one => exact (notMem_empty _ hu).elim
  | @cons i k j T e _ h _ _ _ ih =>
    have hv := (insert_subset_iff.mp ht).2
    have hh := hd.trans (Nat.gcd_dvd_right _ _)
    rcases mem_insert.mp hu with rfl|hu
    · exact Or.inr ⟨_,hv,e,h,hh⟩
    exact ih hv hh hu

theorem prepend (ha : Arc E i k) (hd : d ∣ Sieve.edge n i k)
    (hk : k ∈ U) (h : Link n E U d k j) : Link n E U d i j := by
  by_cases hi : i=k
  · rwa [hi]
  by_cases hj : i=j
  · exact Or.inl hj
  rcases h with rfl|⟨T,ht,e,hp,he⟩
  · exact ha.link hd
  by_cases hv : i ∈ T
  · exact hp.suffix ht he hv
  exact Or.inr ⟨_,insert_subset hk ht,_,.cons ha hp hi hj hv,Nat.dvd_gcd hd he⟩

theorem Link.through (h : Link n E U d i k) (hk : k ∈ U) (hh : Link n E U d k j) :
    Link n E U d i j := by
  rcases h with rfl|⟨T,ht,e,hp,he⟩
  · exact hh
  induction hp with
  | one ha _ => exact prepend ha he hk hh
  | cons ha _ _ _ _ ih =>
    have hu := insert_subset_iff.mp ht
    exact prepend ha (he.trans (Nat.gcd_dvd_left _ _)) hu.1
      (ih hk hh hu.2 (he.trans (Nat.gcd_dvd_right _ _)))

theorem Link.reverse (h : Link n E U d i j) : Link n E U d j i := by
  rcases h with rfl|⟨T,ht,e,hp,he⟩
  · exact Or.inl rfl
  induction hp with
  | one ha _ =>
    rw [Sieve.edge,Nat.gcd_comm] at he
    exact ha.symm.link he
  | @cons i k j T f ha _ _ _ _ ih =>
    obtain ⟨hk,ht⟩ := insert_subset_iff.mp ht
    have hd := ih ht (he.trans (Nat.gcd_dvd_right _ _))
    apply hd.through hk
    apply ha.symm.link
    rw [Sieve.edge,Nat.gcd_comm]
    exact he.trans (Nat.gcd_dvd_left _ _)

end
end Frontier.Paths
