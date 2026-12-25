import Frontier.Barrier.Exact

/-! Sharp size of a fixed menu for a single reoptimized continuation. -/
namespace Frontier.Barrier
open Finset
open scoped Classical
noncomputable section

variable {s : Finset ℕ} {p q : ℕ}

theorem normalized (ha : Allowed s q) (p : ℕ) :
    ∃ x, Best (insert q s) x ∧ x p % 2 = 1 := by
  let L := Plan.ofList (insert q s).toList
  have hv : L.Valid := Plan.ofList_valid _ (nodup_toList _)
  have he : L.rows = insert q s := by simp [L]
  obtain ⟨heq,hb⟩ := root_optimal pos L hv
  rw [he] at heq hb
  let y := witness row L
  have hy : Best (insert q s) y := by
    intro z
    rw [clear_size,clear_size,show profile row (insert q s) 1 y 0 = _ from heq]
    exact hb z
  by_cases hp : y p % 2 = 1
  · exact ⟨y,hy,hp⟩
  let x (i : ℕ) := 1 - y i % 2
  have hs : side s q x = side s q y := by
    unfold side cut
    apply filter_congr
    intro i _
    dsimp [x]
    omega
  refine ⟨x,fun z => ?_,by dsimp [x]; omega⟩
  rw [cost ha.2.2.1,hs,← cost ha.2.2.1]
  exact hy z

theorem upper_serves (hi : Independent s) (hs : s.Nonempty) :
    ∃ U, Serves s U ∧ U.card ≤ 2^(s.card-1) := by
  obtain ⟨p,hp⟩ := hs
  refine ⟨(s.erase p).powerset.image (fun a => profile row s 2 (assignment a)),?_,?_⟩
  · intro q ha
    obtain ⟨y,hy,he⟩ := normalized ha p
    have hc : cut s y 0 ⊆ s.erase p := by
      intro i hi
      obtain ⟨his,hiz⟩ := mem_filter.mp hi
      exact mem_erase.mpr ⟨by rintro rfl; omega,his⟩
    refine ⟨y,hy,mem_image.mpr ⟨_,mem_powerset.mpr hc,?_⟩⟩
    exact same_cut hi ⟨p,hp⟩ (first_side (hc.trans (erase_subset _ _)))
  · rw [← card_erase_of_mem hp,← card_powerset]
    exact card_image_le

theorem sharp (m : ℕ) (hm : 0 < m) :
    ∃ s : Finset ℕ, s.card = m ∧
      (∀ p ∈ s, p.Prime ∧ p ≤ bound m) ∧ (∃ q, Allowed s q) ∧
      (∃ U, Serves s U ∧ U.card = 2^(m-1)) ∧
      (∀ U, Serves s U → 2^(m-1) ≤ U.card) ∧
      (∀ T : Plan ℕ, T.Valid → T.rows = s → (table row T 2).length = 2^m) := by
  obtain ⟨s,hc,hp,⟨q,hq⟩,hb,_⟩ := profile_barrier m hm
  have hs : s.Nonempty := card_pos.mp (hc ▸ hm)
  have h := hq.2.2.1
  have hi : Independent s := ⟨fun i hi => h.large i (mem_insert_of_mem hi),
    fun i hi j hj => h.sep i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)⟩
  have hl (U) (hu : Serves s U) : 2^(m-1) ≤ U.card := by
    have hx := hb U hu
    rw [show 2^m = 2^(m-1)*2 by rw [← pow_succ,Nat.sub_add_cancel hm]] at hx
    omega
  obtain ⟨U,hu,h⟩ := upper_serves hi hs
  rw [hc] at h
  refine ⟨s,hc,hp,⟨q,hq⟩,⟨U,hu,le_antisymm h (hl _ hu)⟩,hl,fun T hv he => ?_⟩
  rw [exact_width hi hs hv he,hc]

end
end Frontier.Barrier
