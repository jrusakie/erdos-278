import Frontier.Layered.Frontier
import Frontier.Antichain

/-! The two procedures return exactly the same minimal vectors. -/
namespace Frontier.Layered
open Finset
variable {I : Type*} [DecidableEq I]
variable {n w a b c : I → ℕ} {d : ℕ} {rows : List I}

theorem unique (hn : ∀ i, 0 < n i) {x y : Entry I}
    (hx : x ∈ results hn rows d) (hy : y ∈ results hn rows d)
    (h : Below d y.vec x.vec) : x = y := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hy
  have hp : (results hn rows d).Pairwise (apart d) := prune_apart _ _
  rcases lt_trichotomy i j with hl|he|hr
  · exact ((hp.rel_get_of_lt hl).2 h).elim
  · rw [he]
  · exact ((hp.rel_get_of_lt hr).1 h).elim

theorem minimal_layers (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n rows.toFinset)
    (a : I → ℕ) :
    (∃ x ∈ results hn rows d, x.vec = profile n rows.toFinset d a) ↔
      ∀ b, Below d (profile n rows.toFinset d b) (profile n rows.toFinset d a) →
        Below d (profile n rows.toFinset d a) (profile n rows.toFinset d b) := by
  constructor
  · rintro ⟨x,hx,he⟩ b hb
    rw [← he] at hb ⊢
    obtain ⟨y,hy,hl⟩ := covers hn hd b
    exact (unique hn hx hy (hl.trans hb)).symm ▸ hl
  · intro hm
    obtain ⟨x,hx,he⟩ := covers hn hd a
    refine ⟨x,hx,?_⟩
    rw [made_result hn hd hx] at he ⊢
    funext z
    by_cases hz : z < d
    · exact le_antisymm (he _ hz) (hm _ he _ hz)
    · have hp := Nat.pos_of_dvd_of_pos hd (span_pos hn _)
      unfold profile
      rw [project_out hp hz,project_out hp hz]

theorem same_vectors (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n rows.toFinset)
    {T : Plan I} (ht : T.Valid) (he : T.rows = rows.toFinset) (v : Vector) :
    (∃ x ∈ results hn rows d, x.vec = v) ↔ ∃ x ∈ table n T d, x.vec = v := by
  have hd' : d ∣ spanOf n T.rows := by rwa [he]
  have hh (a) := Frontier.minimal_iff hn ht hd' a
  simp only [he] at hh
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [made_result hn hd hx,hh,← minimal_layers hn hd]
    exact ⟨x,hx,made_result hn hd hx⟩
  · rintro ⟨x,hx,rfl⟩
    have hu := Frontier.sound hn T ht hd' hx
    rw [he] at hu
    rw [hu,minimal_layers hn hd,← hh]
    exact ⟨x,hx,hu⟩

theorem bound (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n rows.toFinset)
    {T : Plan I} (ht : T.Valid) (he : T.rows = rows.toFinset) :
    (table n T d).length ≤
      (∏ i ∈ rows.toFinset, (n i).gcd d) * ∏ i ∈ rows.toFinset, Glue.lock n rows.toFinset d i := by
  rw [← raw_size hn]
  let L := raw hn rows d
  let f (i : Fin L.length) := (L.get i).lab
  have hd' : d ∣ spanOf n T.rows := by rwa [he]
  have h : ∀ a, ∃ i, Below d (profile n T.rows d (f i)) (profile n T.rows d a) := by
    intro a
    obtain ⟨x,hx,hb⟩ := covers hn hd a
    have hr : x ∈ L := prune_subset _ _ hx
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
    rw [he]
    rw [made_result hn hd hx] at hb
    exact ⟨i,hb⟩
  simpa only [Fintype.card_fin] using width_le hn ht hd' f h

end Frontier.Layered
