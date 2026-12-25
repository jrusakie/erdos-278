import Frontier.Arithmetic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod

/-! A list of choices on specified rows only. Everywhere else the
value is zero. No loop over assignments on the omitted rows. -/
namespace Frontier.Peel
open Finset
open scoped Classical
noncomputable section

variable {I : Type*}

def raw (p : ℕ) : List I → Finset (I → ℕ)
  | [] => {fun _ => 0}
  | i::s => (range p).biUnion fun c => (raw p s).image fun a => Function.update a i c

def colors (p : ℕ) (s : Finset I) := raw p s.toList

def Bounded (p : ℕ) (a : I → ℕ) := ∀ i, a i < p

variable {p : ℕ} {a : I → ℕ} {s : Finset I}

theorem raw_size (p : ℕ) (l : List I) : (raw p l).card ≤ p^l.length := by
  induction l with
  | nil => simp [raw]
  | cons i l ih =>
    rw [raw,List.length_cons,pow_succ']
    apply card_biUnion_le.trans
    have hu : ∀ c ∈ range p,
        ((raw p l).image (fun a => Function.update a i c)).card ≤ p^l.length :=
      fun _ _ => card_image_le.trans ih
    simpa [sum_const] using sum_le_sum hu

theorem raw_mem (hp : 0 < p) (l : List I) (h : a ∈ raw p l) : Bounded p a := by
  induction l generalizing a with
  | nil => simp only [raw,mem_singleton] at h; subst a; exact fun _ => hp
  | cons i l ih =>
    obtain ⟨c,hc,hm⟩ := mem_biUnion.mp h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hm
    intro j
    by_cases hj : j = i
    · subst j; simpa using mem_range.mp hc
    · rw [Function.update_of_ne hj]; exact ih hb j

theorem raw_covers (l : List I) (ha : Bounded p a) :
    ∃ b ∈ raw p l, ∀ i ∈ l, b i = a i := by
  induction l with
  | nil => exact ⟨_,mem_singleton_self _,by simp⟩
  | cons i l ih =>
    obtain ⟨b,hb,hh⟩ := ih
    refine ⟨Function.update b i (a i),mem_biUnion.mpr
      ⟨_,mem_range.mpr (ha i),mem_image.mpr ⟨b,hb,rfl⟩⟩,?_⟩
    intro j hj
    by_cases he : j = i
    · subst j; simp
    rw [Function.update_of_ne he]
    exact hh j ((List.mem_cons.mp hj).resolve_left he)

theorem colors_size (p : ℕ) (s : Finset I) : (colors p s).card ≤ p^s.card := by
  simpa only [colors,length_toList] using raw_size p s.toList

theorem colors_mem (hp : 0 < p) (h : a ∈ colors p s) : Bounded p a :=
  raw_mem hp _ h

theorem colors_cover (s : Finset I) (ha : Bounded p a) :
    ∃ b ∈ colors p s, ∀ i ∈ s, b i = a i := by
  simpa only [colors,mem_toList] using raw_covers s.toList ha

theorem all_colors [Fintype I] (ha : Bounded p a) : a ∈ colors p univ := by
  obtain ⟨b,h,hb⟩ := colors_cover univ ha
  have he : b = a := funext fun i => hb i (mem_univ _)
  exact he ▸ h

end
end Frontier.Peel
