import Frontier.Menu.Expose
import Frontier.Joint

/-! A canonical set of classes for each cut of each tree. -/
namespace Frontier.Menu
open Finset Relabel Separation
open scoped Classical
noncomputable section
variable {d B : ℕ} {u v z : Vector} {A U W : Set Vector}

theorem criterion (hd : 0 < d) (hB : ∀ z ∈ A, mass d z ≤ B)
    (hu : Reduced d U) (hU : U ⊆ A) (hW : W ⊆ A) (hg : Generates d U A) :
    Generates d W A ↔ ∀ v ∈ U, ∃ z ∈ W, Equivalent d v z := by
  refine ⟨classes hd hB hu hU hW hg,?_⟩
  intro h v hv
  apply (hg _ hv).trans
  intro z hz
  obtain ⟨u,hw,he⟩ := h _ hz
  apply ((rigidity hd).mpr he).1.trans
  rintro _ rfl
  exact PriceLe.refl hw

theorem sufficient (h : u ∈ U) (hle : Below d u v) : PriceLe d U v := by
  intro m T _
  refine ⟨u,h,Prod.snd,?_⟩
  unfold invoice
  apply sum_le_sum
  intro i _
  unfold response
  apply sum_le_sum
  intro x hx
  split
  · exact hle x (mem_range.mp hx)
  · exact le_rfl

variable {I : Type*} [DecidableEq I] {n : I → ℕ} {T : Plan I}

def vectors (n : I → ℕ) (T : Plan I) (d : ℕ) :=
  ((table n T d).map Entry.vec).toFinset

def universeOf (n : I → ℕ) (s : Finset I) (d : ℕ) := Set.range (profile n s d)

theorem basic (hn : ∀ i, 0 < n i) (ht : T.Valid) (hd : d ∣ spanOf n T.rows) :
    (↑(vectors n T d) : Set Vector) ⊆ universeOf n T.rows d ∧
    Generates d (↑(vectors n T d)) (universeOf n T.rows d) := by
  constructor
  · intro v hv
    obtain ⟨x,hx,h⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact ⟨x.lab,(sound hn T ht hd hx).symm.trans h⟩
  rintro _ ⟨a,rfl⟩
  obtain ⟨x,hx,he⟩ := complete hn T hd a
  exact sufficient (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)) he

def Basis (d : ℕ) (A : Set Vector) (S : Finset Vector) :=
  (↑S : Set Vector) ⊆ A ∧ Generates d (↑S) A ∧ Reduced d (↑S)

theorem exists_basis (hn : ∀ i, 0 < n i) (ht : T.Valid) (hd : d ∣ spanOf n T.rows) :
    ∃ S ⊆ vectors n T d, Basis d (universeOf n T.rows d) S := by
  have hh := basic hn ht hd
  obtain ⟨S,hs,hg,hr⟩ := reduce hh.2
  exact ⟨S,hs,fun _ hv => hh.1 (hs hv),hg,hr⟩

omit [DecidableEq I] in
theorem property (hn : ∀ i, 0 < n i) {s : Finset I} (hd : d ∣ spanOf n s)
    {S : Finset Vector} (h : Basis d (universeOf n s d) S) :
    let A := universeOf n s d
    (∀ W ⊆ A, Generates d W A ↔ ∀ v ∈ S, ∃ z ∈ W, Equivalent d v z) ∧
    (∀ W : Finset Vector, (↑W : Set Vector) ⊆ A → Generates d (↑W) A → S.card ≤ W.card) ∧
    (∀ k v, v ∈ A →
      (Exposed (spanOf n s) d k A v ↔ ∃ z ∈ S, Equivalent d v z)) := by
  have hp := span_pos hn s
  have he := Nat.pos_of_dvd_of_pos hd hp
  have hm : ∀ v ∈ universeOf n s d, mass d v ≤ spanOf n s := by
    rintro _ ⟨a,rfl⟩
    exact profile_mass n s he a
  exact ⟨fun _ hw => criterion he hm h.2.2 h.1 hw h.2.1,
    fun _ hw hg => minimum he hm h.2.2 h.1 hw h.2.1 hg,
    fun _ _ hv => forced hp hd hm h.2.2 h.1 h.2.1 hv⟩

end
end Frontier.Menu
