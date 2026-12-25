import Frontier.Anchor.Rows

/-! The maximum is determined by one sum per coordinate and one
correction at zero. Each coordinate has at most one more letter than
the number of its strong anchors. -/
namespace Frontier.Anchor
open Finset Orbit
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
variable {D : Finset ℕ} {G : ℕ → Finset I}
variable {H : Finset I}

def formula (n : I → ℕ) (s H : Finset I) (d : ℕ) (D : Finset ℕ) (a : I → ℕ) :=
  (∏ q ∈ D, ∑ x ∈ range q, faces n s H d a q x) * plain (rest n d) H -
    (∏ q ∈ D, faces n s H d a q 0) * (plain (rest n d) H - marked (rest n d) H)

theorem value (hp : Private n s d) (h : Shape n s d D H) (ha : ∀ i ∈ H, a i = 0) :
    (clear n s a).card = formula n s H d D a := by
  apply Nat.eq_sub_of_add_eq
  have he := product h.base (faces n s H d a)
  rw [← h.total] at he
  rw [clear_size,profile_total hp.dpos,← he,sum_mul]
  have hw (k : ℕ) : k = ∑ x ∈ range d, if x = 0 then k else 0 := by
    rw [sum_ite_eq',ite_eq_left (mem_range.mpr hp.dpos)]
  rw [hw ((∏ q ∈ D, faces n s H d a q 0) *
    (plain (rest n d) H - marked (rest n d) H))]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x hx => correction hp h ha (mem_range.mp hx)

theorem zero (h : Shape n s d D H) (ha : ∀ q ∈ D, Disjoint (G q) H) :
    ∀ i ∈ H, place n d D G i = 0 := by
  intro i hi
  rw [place,h.full i hi]
  split
  · rename_i hd
    exact dite_eq_right (fun hs => disjoint_left.mp (ha _ hd) hs hi)
  rfl

def result (n : I → ℕ) (s H : Finset I) (d : ℕ) (D : Finset ℕ) (G : ℕ → Finset I) :=
  formula n s H d D (place n d D G)

theorem closed (hp : Private n s d) (hf : Frame n s d D G)
    (h : Shape n s d D H) (ha : ∀ q ∈ D, Disjoint (G q) H) :
    (clear n s (place n d D G)).card = result n s H d D G ∧
    ∀ a, result n s H d D G ≤ (clear n s a).card := by
  have he := value hp h (zero h ha)
  exact ⟨he,fun a => he.symm.trans_le (winner hp hf _)⟩

end
end Frontier.Anchor
