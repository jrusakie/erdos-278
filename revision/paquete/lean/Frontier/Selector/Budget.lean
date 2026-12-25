import Frontier.Selector.Shape

/-! Local budgets independent of all residue choices. -/
namespace Frontier.Grid.Scheme
open Finset
open scoped Classical
noncomputable section

variable (F : Scheme)

def spent (a : F.Label) (s : ℕ) (t : F.Idx) :=
  univ.filter (fun l => a.tile (F.gate t l) F.S = s)

def opened (D : F.Sets) (a : F.Label) (s : ℕ) (t : F.Idx) :=
  D (F.X t) \ ((F.spent a s t).image fun l => a.tile (F.gate t l) (F.X t))

def cold (D : F.Sets) (a : F.Label) (s : ℕ) (t : F.Idx) :=
  F.opened D a s t \ (univ.image fun u : F.Key × Fin F.r =>
    a.tile (F.edge t u.1 u.2) (F.X t))

def neutral (D : F.Sets) (a : F.Label) (j : F.Key) (c : Bool) :=
  (D (F.B j c)).erase (a.tile (F.tip j) (F.B j true))

def guarded (D : F.Sets) (a : F.Label) (t : F.Idx) (j : F.Key) (c : Bool) :=
  if c = F.link t j then
    D (F.B j c) \ (univ.image fun l => a.tile (F.edge t j l) (F.B j c))
  else F.neutral D a j c

def Heavy (a : F.Label) (A s : ℕ) (t : F.Idx) := F.q ≤ (F.spent a s t).card + 2*A

structure Scale (A : ℕ) : Prop where
  pos : 0 < A
  big : F.V.card * F.r ≤ A
  rpos : 0 < F.r
  eq : F.q = (3*A) * (F.r + 1)

variable {F} {A : ℕ} {a : F.Label} {s s' : ℕ} {t : F.Idx} {D : F.Sets}

theorem paid (a : F.Label) (t : F.Idx) (h : s ≠ s') :
    (F.spent a s t).card + (F.spent a s' t).card ≤ F.q - 1 := by
  have hd : Disjoint (F.spent a s t) (F.spent a s' t) :=
    disjoint_left.mpr fun _ hl hr => h (((mem_filter.mp hl).2).symm.trans (mem_filter.mp hr).2)
  rw [← card_union_of_disjoint hd]
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem Scale.large (h : F.Scale A) : 4*A < F.q := by
  have hu := Nat.mul_le_mul_left (3*A) (show 2 ≤ F.r+1 from Nat.succ_le_succ h.rpos)
  rw [h.eq]
  have := h.pos
  omega

theorem Heavy.unique (h : F.Scale A) (hs : F.Heavy a A s t) (hs' : F.Heavy a A s' t) :
    s = s' := by
  by_contra hne
  have hm := paid a t hne
  have := h.large
  unfold Heavy at hs hs'
  omega

theorem enough_opened (hx : 0 < F.q) (hD : ∀ i, (D i).card = F.sizes i) (a : F.Label) (s : ℕ)
    (t : F.Idx) : 1 ≤ (F.opened D a s t).card := by
  have he : (D (F.X t)).card = F.q := hD _
  apply le_trans _ (le_card_sdiff _ _)
  apply le_trans _ (Nat.sub_le_sub_left card_image_le _)
  have hc : (F.spent a s t).card ≤ F.q - 1 :=
    (card_le_univ _).trans_eq (Fintype.card_fin _)
  omega

theorem cold_size (hD : ∀ i, (D i).card = F.sizes i) (a : F.Label) (s : ℕ)
    (t : F.Idx) :
    F.q - (F.spent a s t).card - F.V.card * F.r ≤ (F.cold D a s t).card := by
  have he : (D (F.X t)).card = F.q := hD _
  have ho : F.q - (F.spent a s t).card ≤ (F.opened D a s t).card := by
    conv_lhs => lhs; rw [← he]
    exact (Nat.sub_le_sub_left card_image_le _).trans (le_card_sdiff _ _)
  apply le_trans _ (le_card_sdiff _ _)
  apply le_trans (Nat.sub_le_sub_right ho _)
  apply Nat.sub_le_sub_left
  exact card_image_le.trans (by simp [Key])

theorem enough_neutral (hD : ∀ i, (D i).card = F.sizes i)
    (a : F.Label) (j : F.Key) (c : Bool) : F.r ≤ (F.neutral D a j c).card := by
  have he : (D (F.B j c)).card = F.r+1 := hD _
  unfold neutral
  by_cases h : a.tile (F.tip j) (F.B j true) ∈ D (F.B j c)
  · rw [card_erase_of_mem h,he]
    exact le_rfl
  · rw [erase_eq_of_notMem h,he]
    exact Nat.le_succ _

theorem enough_guarded (hD : ∀ i, (D i).card = F.sizes i)
    (a : F.Label) (t : F.Idx) (j : F.Key) (c : Bool) :
    (if c = F.link t j then 1 else F.r) ≤ (F.guarded D a t j c).card := by
  unfold guarded
  split
  · have he : (D (F.B j c)).card = F.r+1 := hD _
    apply le_trans _ (le_card_sdiff _ _)
    apply le_trans _ (Nat.sub_le_sub_left card_image_le _)
    simp [he]
  · exact enough_neutral hD a j c

theorem other_cold (h : F.Scale A) (hD : ∀ i, (D i).card = F.sizes i)
    (hs : F.Heavy a A s t) (hne : s ≠ s') :
    3*A*F.r ≤ (F.cold D a s' t).card := by
  apply le_trans _ (cold_size hD a s' t)
  have hm := paid a t hne
  have he := h.eq
  rw [Nat.mul_add,Nat.mul_one] at he
  have := h.big
  unfold Heavy at hs
  omega

end
end Frontier.Grid.Scheme
