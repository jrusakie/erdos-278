import Frontier.Peel.Saturation

/-! A charged vertex pays with new ordered pairs. The bound is
local to the actual residual graph at a node of the calculation. -/
namespace Frontier.Peel
open Finset
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {G : Edges I} {p : ℕ} {a b : I → ℕ}

def choices (G : Edges I) (p : ℕ) :=
  ((colors p (heavy G p)).image (finish G p)).filter (Rich G p)

theorem choices_size (G : Edges I) (p : ℕ) : (choices G p).card ≤ p^(heavy G p).card :=
  (card_le_card (filter_subset _ _)).trans (card_image_le.trans (colors_size _ _))

theorem choices_mem (hG : Simple G) (hp : 0 < p) (h : a ∈ choices G p) : Bounded p a := by
  obtain ⟨b,hb,rfl⟩ := mem_image.mp (mem_filter.mp h).1
  exact (finish_spec hG (colors_mem hp hb)).1

theorem keep (hG : Simple G) (hb : Bounded p b) (h : ∀ i ∈ heavy G p, b i = a i) :
    separated G a ⊆ separated G (finish G p b) := by
  obtain ⟨_,hg,hl⟩ := finish_spec hG hb
  rintro ⟨i,j⟩ hij
  obtain ⟨hm,he⟩ := mem_sep.mp hij
  refine mem_sep.mpr ⟨hm,?_⟩
  by_cases hi : i ∈ heavy G p
  · by_cases hj : j ∈ heavy G p
    · rwa [hg i hi,hg j hj,h i hi,h j hj]
    · exact (hl j hj i (hG i j hm).2).symm
  · exact hl i hi j hm

theorem choices_cover (hG : Simple G) (hp : 0 < p) (ha : Bounded p a) :
    ∃ c ∈ choices G p, separated G a ⊆ separated G c := by
  obtain ⟨b,hb,hs,hr⟩ := rich_extension hG hp ha
  obtain ⟨d,hd,he⟩ := colors_cover (heavy G p) hb
  have hk := keep hG (colors_mem hp hd) he
  refine ⟨finish G p d,mem_filter.mpr ⟨mem_image.mpr ⟨d,hd,rfl⟩,?_⟩,hs.trans hk⟩
  intro i hi
  exact (hr i hi).trans (card_le_card fun _ hj => mem_near.mpr (hk (mem_near.mp hj)))

theorem incidences (G : Edges I) : ∑ i, (near G i).card = G.card := by
  have h : (univ : Finset I) ×ˢ univ = (univ : Edges I) := by ext; simp
  have he : (univ : Edges I).filter (· ∈ G) = G := by ext; simp
  calc
    _ = ∑ e ∈ (univ : Finset I) ×ˢ univ, if e ∈ G then 1 else 0 := by
      rw [sum_product]
      simp only [near,card_filter]
    _ = G.card := by rw [h,← card_filter,he]

theorem payment (h : a ∈ choices G p) :
    (p-1)*(heavy G p).card ≤ (separated G a).card := by
  have hr := (mem_filter.mp h).2
  calc
    _ = ∑ _ ∈ heavy G p, (p-1) := by rw [sum_const,smul_eq_mul,Nat.mul_comm]
    _ ≤ ∑ i ∈ heavy G p, (near (separated G a) i).card := sum_le_sum hr
    _ ≤ ∑ i, (near (separated G a) i).card :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := incidences _

end
end Frontier.Peel
