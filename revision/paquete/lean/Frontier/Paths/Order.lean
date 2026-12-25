import Frontier.Paths.Key

/-! Divisibility of the path keys has a directional meaning:
one can add meetings, without losing any of the prescribed ones. -/
namespace Frontier.Paths
open Finset Peel Conflict
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c x y : I → ℕ} {S T U V W : Finset I}
variable {E F H K : Edges I} {i j k u v : I} {d e f : ℕ}
variable [Fintype I]

def Below (n : I → ℕ) (E : Edges I) (S : Finset I) (a b : I → ℕ) :=
  ∀ i j, key n E S a i j ∣ key n E S b i j

def More (n : I → ℕ) (E : Edges I) (S : Finset I) (a b : I → ℕ) :=
  ∀ x, Fixed S a x → ∃ y, Fixed S b y ∧ outcome n E x ⊆ outcome n E y

def Fewer (n : I → ℕ) (E : Edges I) (S : Finset I) (a b : I → ℕ) :=
  ∀ x, Fixed S a x → ∃ y, Fixed S b y ∧ outcome n E y ⊆ outcome n E x

theorem add_meetings (hn : ∀ i, 0 < n i) (h : Below n E S a b) :
    More n E S a b := by
  intro x hx
  let F := outcome n E x
  have he : F ⊆ E := inter_subset_left
  have hp := (possible (S:=S) (a:=a) (E:=F) hn).mp ⟨x,hx,inter_subset_right⟩
  have hh : Pass n F S b := by
    intro i hi j hj T ht d hd
    have hu := mem_tests.mpr ⟨hi,hj,T,ht,hd.weaken he⟩
    exact (read hu b).mpr (((read hu a).mp (hp i hi j hj T ht d hd)).trans (h i j))
  obtain ⟨y,hy,hy'⟩ := (possible hn).mpr hh
  exact ⟨y,hy,subset_inter he hy'⟩

theorem order (hn : ∀ i, 0 < n i) :
    Below n E S a b ↔ More n E S a b := by
  refine ⟨add_meetings hn,?_⟩
  intro h i j
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨hh,hg⟩ := mem_filter.mp hd
  obtain ⟨hi,hj,T,ht,hp⟩ := mem_tests.mp hh
  obtain ⟨x,hx,F,hF,hf,hp⟩ := hp.probe hg
  obtain ⟨y,hy,he⟩ := h x (fun u hu => hx u (fun h => mem_compl.mp (ht h) hu))
  apply (read hh b).mp
  rw [← hy i hi,← hy j hj]
  exact hp y ((subset_inter hF hf).trans (he.trans inter_subset_right))

theorem equal_below : key n E S a = key n E S b ↔ Below n E S a b ∧ Below n E S b a := by
  constructor
  · intro h
    unfold Below
    rw [h]
    exact ⟨fun _ _ => dvd_refl _,fun _ _ => dvd_refl _⟩
  rintro ⟨h₁,h₂⟩
  exact funext fun i => funext fun j => Nat.dvd_antisymm (h₁ i j) (h₂ i j)

end
end Frontier.Paths
