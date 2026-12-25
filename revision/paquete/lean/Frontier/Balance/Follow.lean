import Frontier.Balance.Step

/-! A smallest nonempty rival set would have to survive both
possible changes of scale, with a consistent routing of the rows. -/
namespace Frontier.Balance
open Finset
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] {K μ S T : ℝ} {r t z y : J → ℝ} {f : J → J}
variable {Z Y : Finset (J → ℝ)}

structure Scheme (K μ : ℝ) (V : ℝ → (J → ℝ) → Finset (J → ℝ) → Prop) : Prop where
  ratio : Ratio K μ
  shape : ∀ {S r Z}, V S r Z → Frame K S r
  exclude : ∀ {S r Z}, V S r Z → ∀ z ∈ Z, ∀ f, z ≠ pack f r
  start : ∃ S r Z, V S r Z
  next : ∀ {S r Z}, V S r Z → ∀ T, T = μ*S ∨ T = μ*(μ*S) →
    ∃ t Y, V T t Y ∧ ∀ y ∈ Y, Near K T y ∧ ∃ z ∈ Z, ∃ f, Moves r t z y f

variable {V : ℝ → (J → ℝ) → Finset (J → ℝ) → Prop}

structure Least (V : ℝ → (J → ℝ) → Finset (J → ℝ) → Prop) (S : ℝ) (r : J → ℝ)
    (Z : Finset (J → ℝ)) : Prop where
  mem : V S r Z
  small : ∀ {T t Y}, V T t Y → Z.card ≤ Y.card

theorem Scheme.follow (h : Scheme K μ V) (hl : Least V S r Z) (hz : z ∈ Z)
    (hs : T = μ*S ∨ T = μ*(μ*S)) :
    ∃ t Y, Least V T t Y ∧ ∃ y ∈ Y, Near K T y ∧ ∃ f, Moves r t z y f := by
  obtain ⟨t,Y,ht,hY⟩ := h.next hl.mem T hs
  have hr := h.shape hl.mem
  have he : T ≤ μ*S := by
    rcases hs with he|he
    · exact he.le
    rw [he]
    exact mul_le_of_le_one_left (mul_pos h.ratio.pos hr.pos).le (by linarith [h.ratio.bound])
  have hex (y) (hy : y ∈ Y) : ∃ z ∈ Z, ∃ f, Moves r t z y f := (hY y hy).2
  choose p hp hq using hex
  have hi (a b) (ha : a ∈ Y) (hb : b ∈ Y) (hh : p a ha = p b hb) : a = b := by
    obtain ⟨_,h₁⟩ := hq a ha
    obtain ⟨_,h₂⟩ := hq b hb
    rw [hh] at h₁
    exact unique h.ratio hr (h.shape ht) he h₁ (hY a ha).1 h₂ (hY b hb).1
  obtain ⟨y,hy,hzy⟩ := surj_on_of_inj_on_of_card_le p hp hi (hl.small ht) z hz
  let F (a : ↥Y) : ↥Z := ⟨p a a.property,hp a a.property⟩
  have hin : Function.Injective F := fun _ _ he =>
    Subtype.ext (hi _ _ _ _ (congrArg Subtype.val he))
  have hc : Y.card ≤ Z.card := by simpa using Fintype.card_le_of_injective F hin
  exact ⟨t,Y,⟨ht,fun h' => hc.trans (hl.small h')⟩,y,hy,(hY y hy).1,by rw [hzy]; exact hq y hy⟩

end
end Frontier.Balance
