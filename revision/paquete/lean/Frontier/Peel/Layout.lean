import Frontier.Peel.Endpoint
import Frontier.Peel.Intervals

/-! Any pattern of separations in one prime power can only be
improved by this family of at most r^(2r) words. -/
namespace Frontier.Peel
open Finset
open scoped Classical
noncomputable section
variable {I : Type*} {w a b : I → ℕ} {s : Finset I} {i : I} {k p : ℕ}

theorem extend (hw : ∀ i, 0 < w i) (hb : ∀ i, w i ∣ b i)
    (hi : i ∈ s) (hm : ∀ j ∈ s, b j ≤ b i) (h : Earlier w b a (s.erase i)) :
    ∃ j ∈ s, Earlier w b (append w (i,j) a) s := by
  obtain ⟨j,hj,hb',hc⟩ := last_tip hw hi h
  obtain ⟨hd,hl,hr⟩ := grid_spec (hw i) hb' (hb i)
  refine ⟨j,hj,?_,?_⟩
  · intro l ht
    by_cases he : l = i
    · subst l; simpa only [append,Function.update_self] using And.intro hr hd
    · simpa only [append,Function.update_of_ne he] using h.1 l (mem_erase.mpr ⟨he,ht⟩)
  · intro u hu v hv he
    have hne : u ≠ i := by
      rintro rfl
      have := hm v hv
      have := hw u
      omega
    by_cases ht : v = i
    · subst v
      simpa only [append,Function.update_of_ne hne,Function.update_self] using (hc u hu he).trans hl
    simpa only [append,Function.update_of_ne hne,Function.update_of_ne ht] using
      h.2 u (mem_erase.mpr ⟨hne,hu⟩) v (mem_erase.mpr ⟨ht,hv⟩) he

theorem layouts_cover (hw : ∀ i, 0 < w i) (hb : ∀ i, w i ∣ b i) (s : Finset I) :
    ∃ a ∈ layouts w s.card s, Earlier w b a s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · subst s; exact ⟨_,mem_singleton_self _,by simp [Earlier]⟩
    obtain ⟨i,hi,hm⟩ := exists_max_image s b h
    obtain ⟨a,ha,he⟩ := ih (s.erase i) (erase_ssubset hi)
    obtain ⟨j,hj,hj'⟩ := extend hw hb hi hm he
    refine ⟨append w (i,j) a,?_,hj'⟩
    rw [← card_erase_add_one hi,layouts]
    exact mem_biUnion.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,mem_image.mpr ⟨a,ha,rfl⟩⟩

def step (p k : ℕ) (d : I → ℕ) := fun i => p^(k-d i)

def unpack (p k : ℕ) (d a : I → ℕ) (i : I) := read p (d i) (a i / step p k d i)

variable [Fintype I]

def columns (p k : ℕ) (d : I → ℕ) :=
  (layouts (step p k d) (Fintype.card I) univ).image (unpack p k d)

theorem columns_size (p k : ℕ) (d : I → ℕ) :
    (columns p k d).card ≤ (Fintype.card I)^(2 * Fintype.card I) :=
  card_image_le.trans (layouts_size _ _ card_univ.le)

theorem columns_cover (hp : 0 < p) {d : I → ℕ} (hd : ∀ i, d i ≤ k) (a : I → ℕ) :
    ∃ b ∈ columns p k d, ∀ i j,
      b i ≡ b j [MOD p^(min (d i) (d j))] → a i ≡ a j [MOD p^(min (d i) (d j))] := by
  let z := fun i => start p k (d i) (a i)
  have hz : ∀ i, step p k d i ∣ z i := fun i => aligned _ _ _ _
  have hw : ∀ i, 0 < step p k d i := fun _ => Nat.pow_pos hp
  obtain ⟨x,hx,he⟩ := layouts_cover hw hz univ
  rw [card_univ] at hx
  let b := unpack p k d x
  have hb (i) : start p k (d i) (b i) = x i := by
    obtain ⟨h,hh⟩ := he.1 i (mem_univ i)
    exact recover hp (hd i) ((Nat.add_le_add_right h _).trans (fits hp (hd i) (a i))) hh
  refine ⟨b,mem_image.mpr ⟨x,hx,rfl⟩,?_⟩
  intro i j
  rw [overlap hp (hd i) (hd j),overlap hp (hd i) (hd j),hb i,hb j]
  rintro ⟨h₁,h₂⟩
  exact ⟨lt_of_not_ge (fun h => h₁.not_ge (he.2 j (mem_univ _) i (mem_univ _) h)),
    lt_of_not_ge (fun h => h₂.not_ge (he.2 i (mem_univ _) j (mem_univ _) h))⟩

end
end Frontier.Peel
