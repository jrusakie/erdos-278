import Frontier.Cut.Product

/-! Prescribed upper bounds for every cell at once. The selected rows
in different cells can overlap. Their high labels must be simultaneous. -/
namespace Frontier.Cut
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} {n a : I → ℕ} {s t : Finset I} {d A B K : ℕ}

def Compatible (n : I → ℕ) (d : ℕ) (U : ℕ → Finset I) :=
  ∀ x < d, ∀ y < d, ∀ i ∈ U x, i ∈ U y → x ≡ y [MOD (n i).gcd d]

def Demands (n : I → ℕ) (t : Finset I) (d : ℕ) (v : Vector) :=
  ∃ (c : I → ℕ) (U : ℕ → Finset I), Compatible n d U ∧
    ∀ x < d, U x ⊆ t ∧ gap (rest n d) t (U x) c ≤ v x

theorem included {u w : Finset I} (h : u ⊆ w) (r : I → ℕ) (t : Finset I) (c : I → ℕ) :
    gap r t w c ≤ gap r t u c :=
  card_le_card (by
    intro x hx
    obtain ⟨hh,hx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hh,fun i hi => hx i (h hi)⟩)

theorem project_low {U : ℕ → Finset I} (hu : Compatible n d U)
    (ht : ∀ x < d, U x ⊆ t) : ∃ b, ∀ x < d, U x ⊆ slice n t d b x := by
  have H (i : I) : ∃ z, ∀ x < d, i ∈ U x → x ≡ z [MOD (n i).gcd d] := by
    by_cases h : ∃ y < d, i ∈ U y
    · obtain ⟨y,hy,hi⟩ := h
      exact ⟨y,fun x hx hj => hu _ hx _ hy i hj hi⟩
    · exact ⟨0,fun x hx hi => (h ⟨x,hx,hi⟩).elim⟩
  choose b hb using H
  exact ⟨b,fun x hx _ hi => mem_filter.mpr ⟨ht x hx hi,hb _ x hx hi⟩⟩

theorem demands_iff (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n t) (v : Vector) :
    (∃ a, Below d (profile n t d a) v) ↔ Demands n t d v := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,c,hc⟩ := split hn hd a
    refine ⟨c,slice n t d b,?_,fun x hx => ⟨filter_subset _ _,(hc x hx).symm.trans_le (ha x hx)⟩⟩
    intro x _ y _ i hi hj
    exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  · rintro ⟨c,U,hu,h⟩
    obtain ⟨b,hb⟩ := project_low hu (fun x hx => (h x hx).1)
    refine ⟨labels n t d b c,?_⟩
    intro x hx
    rw [cell hn hd _ _ hx]
    exact (included (hb x hx) _ _ _).trans (h x hx).2

def Required (n : I → ℕ) (t : Finset I) (d : ℕ) (v : Vector) :=
  ∃ (c : I → ℕ) (U : ℕ → Finset I), Compatible n d U ∧
    ∀ x < d, U x ⊆ t ∧ (0 < v x → gap (rest n d) t (U x) c = 0)

variable [DecidableEq I]

theorem covers_iff (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : (spanOf n s).gcd (spanOf n t) = d) (a : I → ℕ) :
    (∃ b, (clear n (s ∪ t) (stitch s a b)).card = 0) ↔
      Required n t d (profile n s d a) := by
  have he : d ∣ spanOf n t := hd ▸ Nat.gcd_dvd_right _ _
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨c,U,hu,h⟩ := (demands_iff hn he _).mp ⟨b,Below.refl _ _⟩
    rw [glue hn hst hd,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at hb
    refine ⟨c,U,hu,fun x hx => ⟨(h x hx).1,fun hp => Nat.eq_zero_of_le_zero ?_⟩⟩
    have hi := (Nat.mul_eq_zero.mp (hb x (mem_range.mpr hx))).resolve_left hp.ne'
    exact (h x hx).2.trans_eq hi
  · rintro ⟨c,U,hu,h⟩
    obtain ⟨b,hb⟩ := project_low hu (fun x hx => (h x hx).1)
    refine ⟨labels n t d b c,?_⟩
    rw [glue hn hst hd]
    apply sum_eq_zero
    intro x hx
    rw [cell hn he _ _ (mem_range.mp hx)]
    rcases Nat.eq_zero_or_pos (profile n s d a x) with h0|hp
    · rw [h0,zero_mul]
    have hm := (included (hb x (mem_range.mp hx)) (rest n d) t c).trans_eq
      ((h x (mem_range.mp hx)).2 hp)
    rw [Nat.eq_zero_of_le_zero hm,mul_zero]

end
end Frontier.Cut
