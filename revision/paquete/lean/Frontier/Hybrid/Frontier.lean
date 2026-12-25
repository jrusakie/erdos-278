import Frontier.Hybrid.Return

/-! A frontier computation whose search limits for fixed d are
independent of the sizes of all high moduli. -/
namespace Frontier.Hybrid
open Finset
variable {I : Type*} [LinearOrder I]
variable {n b c : I → ℕ} {d : ℕ} {t : Finset I} {x y : Fin d} {e : I × I}
variable {rows : List I} {a : I → ℕ}

def candidates (hn : ∀ i, 0 < n i) (rows : List I) (d : ℕ) :=
  let t := rows.toFinset
  (Layered.grid (fun i => (n i).gcd d) rows.dedup).flatMap fun b =>
    (limited (anchors n t d) (2^(shared n t d b).card)).map (propose hn rows d b)

def results (hn : ∀ i, 0 < n i) (rows : List I) (d : ℕ) :=
  prune d (candidates hn rows d)

theorem made_result (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n rows.toFinset)
    {e : Entry I} (he : e ∈ results hn rows d) :
    e.vec = profile n rows.toFinset d e.lab := by
  obtain ⟨b,_,h⟩ := List.mem_flatMap.mp (prune_subset _ _ he)
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  exact realize hn hd b a

theorem covers (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n rows.toFinset) (f : I → ℕ) :
    ∃ e ∈ results hn rows d, Below d e.vec (profile n rows.toFinset d f) := by
  obtain ⟨b,c,hc⟩ := Cut.split hn hd f
  obtain ⟨v,hv,hv'⟩ := Layered.grid_covers (fun i => (n i).gcd d) b
    (fun i => Nat.gcd_pos_of_pos_left _ (hn i)) rows.dedup
  rw [List.toFinset_dedup] at hv'
  obtain ⟨a,ha,ha'⟩ := layer_opt hn rows.toFinset d v c
  have hh : propose hn rows d v a ∈ candidates hn rows d :=
    List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨a,ha,rfl⟩⟩
  obtain ⟨e,he,hle⟩ := prune_covers d _ hh
  refine ⟨e,he,hle.trans ?_⟩
  intro z hz
  change (stack n rows.toFinset d v a z).cost ≤ _
  rw [read_stack n rows.toFinset v a ⟨z,hz⟩,hc _ hz,Layered.slice_eq hv']
  exact ha' ⟨z,hz⟩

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

theorem same_vectors (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n rows.toFinset)
    {T : Plan I} (ht : T.Valid) (he : T.rows = rows.toFinset) (v : Vector) :
    (∃ x ∈ results hn rows d, x.vec = v) ↔ ∃ x ∈ table n T d, x.vec = v := by
  have hd' : d ∣ spanOf n T.rows := by rwa [he]
  have hs (x) (hx : x ∈ table n T d) := Frontier.sound hn T ht hd' hx
  have hc (a) := Frontier.complete hn T hd' a
  rw [he] at hs hc
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hu⟩ := hc x.lab
    obtain ⟨z,hz,hv⟩ := covers hn hd y.lab
    rw [← hs _ hy] at hv
    rw [← made_result hn hd hx] at hu
    have hh := unique hn hx hz (hv.trans hu)
    refine ⟨y,hy,?_⟩
    rw [← hh] at hv
    funext j
    by_cases hj : j < d
    · exact le_antisymm (hu _ hj) (hv _ hj)
    · rw [hs _ hy,made_result hn hd hx]
      have hp := Nat.pos_of_dvd_of_pos hd (span_pos hn _)
      unfold profile
      rw [project_out hp hj,project_out hp hj]
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hu⟩ := covers hn hd x.lab
    obtain ⟨z,hz,hv⟩ := hc y.lab
    rw [← hs _ hx] at hu
    rw [← made_result hn hd hy] at hv
    have hh := no_strict n hx hz (hv.trans hu)
    refine ⟨y,hy,?_⟩
    rw [← hh] at hv
    funext j
    by_cases hj : j < d
    · exact le_antisymm (hu _ hj) (hv _ hj)
    · rw [hs _ hx,made_result hn hd hy]
      have hp := Nat.pos_of_dvd_of_pos hd (span_pos hn _)
      unfold profile
      rw [project_out hp hj,project_out hp hj]

end Frontier.Hybrid
