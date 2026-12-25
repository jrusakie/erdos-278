import Frontier.Sieve.Terms

/-! A simple path with specified internal vertices and gcd of
the traversed edge moduli. Either orientation may be supplied. -/
namespace Frontier.Paths
open Finset Peel Conflict
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c x y : I → ℕ} {S T U V W : Finset I}
variable {E F H K : Edges I} {i j k u v : I} {d e f : ℕ}

def Arc (E : Edges I) (i j : I) := (i,j) ∈ E ∨ (j,i) ∈ E

theorem Arc.symm (h : Arc E i j) : Arc E j i := Or.symm h

inductive Segment (n : I → ℕ) (E : Edges I) : I → I → Finset I → ℕ → Prop
  | one {i j : I} (h : Arc E i j) (he : i ≠ j) :
      Segment n E i j ∅ (Sieve.edge n i j)
  | cons {i k j : I} {T : Finset I} {d : ℕ} (h : Arc E i k) (t : Segment n E k j T d)
      (hi : i ≠ k) (hj : i ≠ j) (hh : i ∉ T) :
      Segment n E i j (insert k T) ((Sieve.edge n i k).gcd d)

theorem Segment.ends (h : Segment n E i j T d) : i ≠ j ∧ i ∉ T ∧ j ∉ T := by
  induction h with
  | one _ he => simp [he]
  | cons _ _ hi hj hh ih =>
    exact ⟨hj,fun ht => (mem_insert.mp ht).elim hi hh,
      fun ht => (mem_insert.mp ht).elim ih.1.symm ih.2.2⟩

theorem Segment.divides (h : Segment n E i j T d) : d ∣ n i ∧ d ∣ n j := by
  induction h with
  | one => exact ⟨Nat.gcd_dvd_left _ _,Nat.gcd_dvd_right _ _⟩
  | cons _ _ _ _ _ ih =>
    exact ⟨(Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _),(Nat.gcd_dvd_right _ _).trans ih.2⟩

theorem Segment.weaken (h : Segment n E i j T d) (he : E ⊆ F) : Segment n F i j T d := by
  induction h with
  | one ha hi => exact .one (ha.imp (fun ht => he ht) (fun ht => he ht)) hi
  | cons ha _ hi hj hh ih => exact .cons (ha.imp (fun ht => he ht) (fun ht => he ht)) ih hi hj hh

def Link (n : I → ℕ) (E : Edges I) (U : Finset I) (d : ℕ) (i j : I) :=
  i=j ∨ ∃ T ⊆ U, ∃ e, Segment n E i j T e ∧ d ∣ e

theorem Link.lower (h : Link n E U d i j) (hf : f ∣ d) : Link n E U f i j := by
  rcases h with ha|⟨T,ht,e,he,hd⟩
  · exact Or.inl ha
  exact Or.inr ⟨T,ht,e,he,hf.trans hd⟩

theorem Link.enlarge (h : Link n E U d i j) (hu : U ⊆ V) : Link n E V d i j := by
  rcases h with ha|⟨T,ht,e,he,hd⟩
  · exact Or.inl ha
  exact Or.inr ⟨T,ht.trans hu,e,he,hd⟩

theorem Link.divides (h : Link n E U d i j) (he : i ≠ j) : d ∣ n i ∧ d ∣ n j := by
  obtain ⟨T,_,e,hp,hd⟩ := h.resolve_left he
  exact ⟨hd.trans hp.divides.1,hd.trans hp.divides.2⟩

end
end Frontier.Paths
