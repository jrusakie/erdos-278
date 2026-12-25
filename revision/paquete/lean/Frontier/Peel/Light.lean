import Frontier.Peel.Color

/-! Edges are recorded in both directions. A single pass suffices:
vertices of degree below the alphabet size never need to branch. -/
namespace Frontier.Peel
open Finset
open scoped Classical
noncomputable section

variable {I : Type*}

abbrev Edges (I : Type*) := Finset (I × I)

def Simple (G : Edges I) :=
  ∀ i j, (i,j) ∈ G → i ≠ j ∧ (j,i) ∈ G

def separated (G : Edges I) (a : I → ℕ) := G.filter fun e => a e.1 ≠ a e.2

variable [Fintype I]

def near (G : Edges I) (i : I) := univ.filter fun j => (i,j) ∈ G

def heavy (G : Edges I) (p : ℕ) := univ.filter fun i => p ≤ (near G i).card

def free (G : Edges I) (p : ℕ) (a : I → ℕ) (i : I) :=
  range p \ (near G i).image a

def paint (G : Edges I) (p : ℕ) (a : I → ℕ) (i : I) : I → ℕ :=
  if h : (free G p a i).Nonempty then Function.update a i ((free G p a i).min' h) else a

def finish (G : Edges I) (p : ℕ) (a : I → ℕ) :=
  (univ \ heavy G p).toList.foldl (paint G p) a

variable {G : Edges I} {p : ℕ} {a : I → ℕ} {i j : I}

theorem mem_near : j ∈ near G i ↔ (i,j) ∈ G := by simp [near]

theorem light : i ∉ heavy G p ↔ (near G i).card < p := by simp [heavy]

theorem spare (h : i ∉ heavy G p) (a : I → ℕ) : (free G p a i).Nonempty := by
  apply sdiff_nonempty.mpr
  intro hh
  have hc := (card_le_card hh).trans card_image_le
  rw [card_range] at hc
  exact (light.mp h).not_ge hc

theorem painted (h : i ∉ heavy G p) (a : I → ℕ) :
    paint G p a i i < p ∧ (∀ j, (i,j) ∈ G → paint G p a i i ≠ a j) ∧
    ∀ j, j ≠ i → paint G p a i j = a j := by
  have hh := spare h a
  have hm := mem_sdiff.mp ((free G p a i).min'_mem hh)
  rw [paint,dite_eq_left hh,Function.update_self]
  exact ⟨mem_range.mp hm.1,fun j hj he =>
    hm.2 (mem_image.mpr ⟨j,mem_near.mpr hj,he.symm⟩),
    fun _ hj => Function.update_of_ne hj _ _⟩

theorem finishing (hG : Simple G) (l : List I) (hl : ∀ i ∈ l, i ∉ heavy G p)
    (ha : Bounded p a) :
    let b := l.foldl (paint G p) a
    Bounded p b ∧ (∀ i, i ∉ l → b i = a i) ∧
      ∀ i ∈ l, ∀ j, (i,j) ∈ G → b i ≠ b j := by
  induction l generalizing a with
  | nil => exact ⟨ha,fun _ _ => rfl,by simp⟩
  | cons i l ih =>
    rw [List.foldl_cons]
    obtain ⟨hc,hd,he⟩ := painted (hl i List.mem_cons_self) a
    have hu : Bounded p (paint G p a i) := by
      intro j
      by_cases hj : j = i
      · exact hj ▸ hc
      · rw [he j hj]; exact ha _
    obtain ⟨h₁,h₂,h₃⟩ := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) hu
    refine ⟨h₁,?_,?_⟩
    · intro j hj
      rw [List.mem_cons,not_or] at hj
      exact (h₂ _ hj.2).trans (he j hj.1)
    · intro k hk j hj
      by_cases h : k ∈ l
      · exact h₃ k h j hj
      by_cases h' : j ∈ l
      · exact (h₃ j h' k (hG k j hj).2).symm
      have hk' := (List.mem_cons.mp hk).resolve_right h
      subst k
      rw [h₂ i h,h₂ j h',he j (hG i j hj).1.symm]
      exact hd j hj

theorem finish_spec (hG : Simple G) (ha : Bounded p a) :
    Bounded p (finish G p a) ∧ (∀ i ∈ heavy G p, finish G p a i = a i) ∧
      ∀ i, i ∉ heavy G p → ∀ j, (i,j) ∈ G → finish G p a i ≠ finish G p a j := by
  have h := finishing hG (univ \ heavy G p).toList
    (by intro i hi; simpa using hi) ha
  simpa [finish] using h

end
end Frontier.Peel
