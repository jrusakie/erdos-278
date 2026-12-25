import Frontier.Orbit.Atoms

/-! Any isometry on a family of residue classes at different levels
extends to an automorphism of the entire residue space. -/
namespace Frontier.Orbit
open Finset
open scoped Classical
noncomputable section
variable {I : Type*} {n a b : I → ℕ} {s : Finset I} {d : ℕ}

theorem point (hd : 0 < d) (hs : ∀ i ∈ s, n i ∣ d) (h : Same n s a b)
    {x : ℕ} (hx : x < d) :
    ∃ y < d, ∀ i ∈ s, ∀ e, e ∣ n i → (x ≡ a i [MOD e] ↔ y ≡ b i [MOD e]) := by
  let t := (s ×ˢ range (d+1)).filter fun j => j.2 ∣ n j.1
  let m := fun j : I × ℕ => max 1 j.2
  have hm (j) (hj : j ∈ t) : m j = j.2 ∧ j.2 ∣ n j.1 ∧ j.1 ∈ s := by
    obtain ⟨hl,hr⟩ := mem_filter.mp hj
    have hi := (mem_product.mp hl).1
    exact ⟨max_eq_right (Nat.pos_of_dvd_of_pos (hr.trans (hs _ hi)) hd),hr,hi⟩
  have hv : ∀ j ∈ t, m j ∣ d := by
    intro j hj
    obtain ⟨h₁,h₂,h₃⟩ := hm _ hj
    rw [h₁]
    exact h₂.trans (hs _ h₃)
  have hc : Same m t (a ∘ Prod.fst) (b ∘ Prod.fst) := by
    intro j hj k hk e he hf
    obtain ⟨h₁,h₂,h₃⟩ := hm _ hj
    obtain ⟨h₄,h₅,h₆⟩ := hm _ hk
    rw [h₁] at he
    rw [h₄] at hf
    exact h _ h₃ _ h₆ e (he.trans h₂) (hf.trans h₅)
  obtain ⟨y,hy,he⟩ := realize (fun _ => le_max_left 1 _) hv hc hx
  refine ⟨y,hy,fun i hi e hed => ?_⟩
  have hl : (i,e) ∈ t := mem_filter.mpr ⟨mem_product.mpr ⟨hi,
    mem_range_succ_iff.mpr (Nat.le_of_dvd hd (hed.trans (hs i hi)))⟩,hed⟩
  have hh := he _ hl
  rw [(hm _ hl).1] at hh
  exact hh

theorem append [DecidableEq I] (hd : 0 < d) (hs : ∀ i ∈ s, n i ∣ d) (h : Same n s a b)
    {t : Finset I} (ht : ∀ i ∈ t, n i = d) :
    ∃ c, Same n (s ∪ t) a c ∧ ∀ i ∈ s, c i = b i := by
  induction t using Finset.induction_on with
  | empty => rw [union_empty]; exact ⟨b,h,fun _ _ => rfl⟩
  | @insert i t _ ih =>
    obtain ⟨c,hc,he⟩ := ih (fun j hj => ht j (mem_insert_of_mem hj))
    by_cases hi : i ∈ s ∪ t
    · rw [union_insert,insert_eq_of_mem hi]
      exact ⟨c,hc,he⟩
    have hu : ∀ j ∈ s ∪ t, n j ∣ d := by
      intro j hj
      rcases mem_union.mp hj with h₁ | h₂
      · exact hs j h₁
      rw [ht j (mem_insert_of_mem h₂)]
    obtain ⟨y,_,hy⟩ := point hd hu hc (Nat.mod_lt (a i) hd)
    let w := Function.update c i y
    have hw (j) (hj : j ∈ s ∪ t) : w j = c j :=
      Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj) _ _
    have h₀ (j) (hj : j ∈ s ∪ t) (e) (hf : e ∣ n j) :
        a i ≡ a j [MOD e] ↔ w i ≡ w j [MOD e] := by
      have hh := hy j hj e hf
      rw [hw j hj, show w i = y from Function.update_self ..]
      have hv := (Nat.mod_modEq (a i) d).of_dvd (hf.trans (hu j hj))
      exact ⟨fun h₁ => hh.mp (hv.trans h₁),fun h₁ => hv.symm.trans (hh.mpr h₁)⟩
    refine ⟨w,?_,fun j hj => (hw j (mem_union_left _ hj)).trans (he j hj)⟩
    rw [union_insert]
    intro j hj k hk e hj' hk'
    rcases mem_insert.mp hj with hij|hu'
    · subst j
      rcases mem_insert.mp hk with hik|hk₀
      · subst k
        exact iff_of_true (Nat.ModEq.refl _) (Nat.ModEq.refl _)
      exact h₀ k hk₀ e hk'
    rcases mem_insert.mp hk with hik|hk₀
    · subst k
      exact ⟨fun h₁ => ((h₀ j hu' e hj').mp h₁.symm).symm,
        fun h₁ => ((h₀ j hu' e hj').mpr h₁.symm).symm⟩
    rw [hw j hu',hw k hk₀]
    exact hc j hu' k hk₀ e hj' hk'

structure Motion (d : ℕ) (f : ℕ → ℕ) : Prop where
  perm : Set.BijOn f (↑(range d)) (↑(range d))
  keep : ∀ x < d, ∀ y < d, ∀ e, e ∣ d → (x ≡ y [MOD e] ↔ f x ≡ f y [MOD e])

theorem extend (hd : 0 < d) (hs : ∀ i ∈ s, n i ∣ d) (h : Same n s a b) :
    ∃ f, Motion d f ∧ ∀ i ∈ s, ∀ x < d, (x ≡ a i [MOD n i] ↔ f x ≡ b i [MOD n i]) := by
  let m := Sum.elim n (fun _ : ℕ => d)
  let a' := Sum.elim a (id : ℕ → ℕ)
  let b' := Sum.elim b (id : ℕ → ℕ)
  let u := s.image (Sum.inl : I → I ⊕ ℕ)
  let v := (range d).image (Sum.inr : ℕ → I ⊕ ℕ)
  have hu : ∀ i ∈ u, m i ∣ d := by
    rintro _ hi
    obtain ⟨i,hi₀,rfl⟩ := mem_image.mp hi
    exact hs _ hi₀
  have hv : ∀ i ∈ v, m i = d := by
    rintro _ hi
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    rfl
  have hh : Same m u a' b' := by
    intro i hi j hj
    obtain ⟨i,hi₀,rfl⟩ := mem_image.mp hi
    obtain ⟨j,hj₀,rfl⟩ := mem_image.mp hj
    exact h _ hi₀ _ hj₀
  obtain ⟨c,hc,he⟩ := append hd hu hh hv
  let f (x) := c (.inr x) % d
  have hl (x) (hx : x < d) : Sum.inr x ∈ u ∪ v :=
    mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hx))
  have hr (x y e : ℕ) (hed : e ∣ d) : (c (.inr x) ≡ y [MOD e]) ↔ (f x ≡ y [MOD e]) := by
    have he' := (Nat.mod_modEq (c (.inr x)) d).of_dvd hed
    exact ⟨fun h => he'.trans h,fun h => he'.symm.trans h⟩
  have hk (x) (hx : x < d) (y) (hy : y < d) (e) (hed : e ∣ d) :
      x ≡ y [MOD e] ↔ f x ≡ f y [MOD e] := by
    have ht : x ≡ y [MOD e] ↔ c (.inr x) ≡ c (.inr y) [MOD e] :=
      hc _ (hl _ hx) _ (hl _ hy) e hed hed
    rw [ht,hr _ _ _ hed]
    have hw := (Nat.mod_modEq (c (.inr y)) d).of_dvd hed
    exact ⟨fun h => h.trans hw.symm,fun h => h.trans hw⟩
  have hm : Set.MapsTo f (↑(range d)) (↑(range d)) := fun i _ => mem_range.mpr (Nat.mod_lt _ hd)
  have hin : Set.InjOn f (↑(range d)) := by
    intro x hx y hy he
    exact ((hk _ (mem_range.mp hx) _ (mem_range.mp hy) d (dvd_refl _)).mpr
      (by rw [he])).eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  refine ⟨f,⟨⟨hm,hin,surjOn_of_injOn_of_card_le _ hm hin le_rfl⟩,hk⟩,?_⟩
  intro i hi x hx
  have hu' : Sum.inl i ∈ u := mem_image_of_mem _ hi
  have hy : x ≡ a i [MOD n i] ↔ c (.inr x) ≡ c (.inl i) [MOD n i] :=
    hc _ (hl _ hx) _ (mem_union_left _ hu') _ (hs _ hi) (dvd_refl _)
  rw [hy,hr _ _ _ (hs _ hi),he _ hu']
  rfl

end
end Frontier.Orbit
