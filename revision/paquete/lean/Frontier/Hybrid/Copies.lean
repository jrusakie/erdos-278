import Frontier.Hybrid.Edges

/-! Give a local copy to each occurrence of a row outside the anchors.
For counting edges, projection back to original rows is injective. -/
namespace Frontier.Hybrid
open Finset
variable {I : Type*} [LinearOrder I]
variable {n b c : I → ℕ} {d : ℕ} {t : Finset I} {x y : Fin d} {e : I × I}

abbrev Node (I : Type*) (d : ℕ) := I × Option (Fin d)
abbrev Link (I : Type*) (d : ℕ) := Node I d × Node I d

def vertex (J : Finset I) (x : Fin d) (i : I) : Node I d :=
  (i,if i ∈ J then none else some x)

def arc (J : Finset I) (x : Fin d) (e : I × I) : Link I d :=
  (vertex J x e.1,vertex J x e.2)

def forget (f : Link I d) : I × I := (f.1.1,f.2.1)

def graph (n : I → ℕ) (t : Finset I) (d : ℕ) (b : I → ℕ) : Finset (Link I d) :=
  univ.biUnion fun x : Fin d => (edges n t d b x).image (arc (anchors n t d) x)

theorem in_graph {f : Link I d} :
    f ∈ graph n t d b ↔ ∃ x : Fin d, ∃ e ∈ edges n t d b x, arc (anchors n t d) x e = f := by
  simp only [graph,mem_biUnion,mem_univ,true_and,mem_image]

theorem same_edge (hn : ∀ i, 0 < n i) (hx : e ∈ edges n t d b x)
    (hy : e ∈ edges n t d b y) : arc (anchors n t d) x e = arc (anchors n t d) y e := by
  by_cases hh : x = y
  · rw [hh]
  · obtain ⟨hl,hr⟩ := repeats hn hx hy hh
    simp [arc,vertex,hl,hr]

theorem projection (hn : ∀ i, 0 < n i) :
    Set.InjOn (forget (I := I) (d := d)) (graph n t d b : Set (Link I d)) := by
  intro f hf g hg he
  obtain ⟨x,u,hu,rfl⟩ := in_graph.mp hf
  obtain ⟨y,v,hv,rfl⟩ := in_graph.mp hg
  change u = v at he
  subst v
  exact same_edge hn hu hv

def commonVars (J : Finset I) (d : ℕ) : Finset (Node I d) :=
  J.image fun i => (i,none)

def localVars (U J : Finset I) (x : Fin d) : Finset (Node I d) :=
  (U \ J).image fun i => (i,some x)

def scope (n : I → ℕ) (t : Finset I) (d : ℕ) (b : I → ℕ) (x : Fin d) :=
  commonVars (anchors n t d) d ∪ localVars (users n t d b x) (anchors n t d) x

theorem disjoint (U J : Finset I) (x : Fin d) :
    Disjoint (commonVars J d) (localVars U J x) := by
  rw [disjoint_left]
  rintro z hz hh
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  obtain ⟨j,_,he⟩ := mem_image.mp hh
  simp at he

theorem belongs {i : I} (h : vertex (anchors n t d) y i ∈ scope n t d b x) :
    i ∈ anchors n t d ∨ y = x := by
  by_cases hi : i ∈ anchors n t d
  · exact .inl hi
  · right
    simp [scope,commonVars,localVars,vertex,hi] at h
    aesop

end Frontier.Hybrid
