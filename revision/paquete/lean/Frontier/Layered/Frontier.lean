import Frontier.Layered.Grid

/-! Drop-in replacement for the frontier of a block at any divisor.
The local high optimizers are chosen independently. -/
namespace Frontier.Layered
open Finset
variable {I : Type*} [DecidableEq I]
variable {n w a b c : I → ℕ} {d : ℕ} {rows : List I}

def results (hn : ∀ i, 0 < n i) (rows : List I) (d : ℕ) :=
  prune d (raw hn rows d)

theorem made_result (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n rows.toFinset)
    {e : Entry I} (he : e ∈ results hn rows d) :
    e.vec = profile n rows.toFinset d e.lab := by
  obtain ⟨b,_,h⟩ := List.mem_flatMap.mp (prune_subset _ _ he)
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  exact realize hn hd b a

omit [DecidableEq I] in
theorem slice_eq {t : Finset I} (h : ∀ i ∈ t, b i ≡ a i [MOD (n i).gcd d]) (x : ℕ) :
    slice n t d b x = slice n t d a x := by
  exact filter_congr fun i hi => ⟨fun h₀ => h₀.trans (h i hi),fun h₀ => h₀.trans (h i hi).symm⟩

theorem covers (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n rows.toFinset) (f : I → ℕ) :
    ∃ e ∈ results hn rows d, Below d e.vec (profile n rows.toFinset d f) := by
  obtain ⟨b,c,hc⟩ := Cut.split hn hd f
  obtain ⟨v,hv,hv'⟩ := grid_covers (fun i => (n i).gcd d) b
    (fun i => Nat.gcd_pos_of_pos_left _ (hn i)) rows.dedup
  obtain ⟨a,ha,ha'⟩ := grid_covers (Glue.lock n rows.toFinset d) c
    (fun i => Nat.pos_of_dvd_of_pos (Glue.lock_high _ _ _ i) (Cut.positive hn d i)) rows.dedup
  have hh : propose hn rows d v a ∈ raw hn rows d :=
    List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨a,ha,rfl⟩⟩
  obtain ⟨e,he,hle⟩ := prune_covers d _ hh
  refine ⟨e,he,hle.trans ?_⟩
  intro x hx
  rw [List.toFinset_dedup] at hv' ha'
  rw [hc _ hx,slice_eq hv']
  exact compare_labels hn ha' v hx

theorem criterion (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n rows.toFinset) (v : Vector) :
    (∃ f, Below d (profile n rows.toFinset d f) v) ↔
    ∃ e ∈ results hn rows d, Below d e.vec v := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨e,he,hh⟩ := covers hn hd f
    exact ⟨e,he,hh.trans hf⟩
  · rintro ⟨e,he,hh⟩
    rw [made_result hn hd he] at hh
    exact ⟨_,hh⟩

end Frontier.Layered
