import Frontier.Cut.Local

/-! A secondary statistic of the optimal prefix profiles. The value
also has a direct measurement by a single new row. -/
namespace Frontier.Cut
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} {n a : I → ℕ} {s t : Finset I} {d A B K : ℕ}

def Defect (n : I → ℕ) (s : Finset I) (d A K : ℕ) :=
  (∀ a, (clear n s a).card = A → ∀ z < d, K ≤ off n s d a z) ∧
  ∃ a, (clear n s a).card = A ∧ ∃ z < d, off n s d a z = K

def Together (n : I → ℕ) (s : Finset I) (d A : ℕ) :=
  ∃ a, (clear n s a).card = A ∧ ∃ z < d, profile n s d a z = A

theorem exists_defect (hd : 0 < d) (ha : MinimumHoles n s A) :
    ∃ K, Defect n s d A K := by
  obtain ⟨a,h⟩ := ha.2
  have hh : ∃ k, ∃ b, (clear n s b).card = A ∧ ∃ z < d, off n s d b z = k :=
    ⟨_,a,h,0,hd,rfl⟩
  exact ⟨Nat.find hh,fun b hb z hz => Nat.find_min' hh ⟨b,hb,z,hz,rfl⟩,Nat.find_spec hh⟩

theorem defect_le (hk : Defect n s d A K) : K ≤ A ∧ A ≤ spanOf n s := by
  obtain ⟨a,ha,z,hz,hk'⟩ := hk.2
  rw [← hk',← ha]
  exact ⟨total_outside (Nat.zero_lt_of_lt hz) _ _ _ _,
    (card_le_card (filter_subset _ _)).trans_eq (card_range _)⟩

theorem zero_iff (hk : Defect n s d A K) : K = 0 ↔ Together n s d A := by
  have h (a : I → ℕ) (z : ℕ) (hz : z < d) :
      off n s d a z + profile n s d a z = (clear n s a).card := by
    have hh := removed (Nat.zero_lt_of_lt hz) (dvd_refl _) n s a z
    rwa [Nat.mod_eq_of_lt hz] at hh
  constructor
  · intro h0
    obtain ⟨a,ha,z,hz,hk'⟩ := hk.2
    exact ⟨a,ha,z,hz,by have := h a z hz; omega⟩
  · rintro ⟨a,ha,z,hz,he⟩
    have := h a z hz
    have := hk.1 a ha z hz
    omega

theorem single (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n s)
    (ha : MinimumHoles n s 1) : Together n s d 1 := by
  obtain ⟨a,h⟩ := ha.2
  obtain ⟨x,hx⟩ := card_pos.mp (h.ge : 1 ≤ (clear n s a).card)
  obtain ⟨hx,hh⟩ := mem_clear.mp hx
  have hp := Nat.pos_of_dvd_of_pos hd (span_pos hn s)
  refine ⟨a,h,x%d,Nat.mod_lt _ hp,?_⟩
  have hu := removed hp (dvd_refl _) n s a x
  have hl : 1 ≤ profile n s d a (x%d) := by
    unfold profile project
    apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hx))
    rw [ite_eq_left rfl,free,ite_eq_left hh]
  omega

variable [DecidableEq I]

theorem from_plan (hn : ∀ i, 0 < n i) {T : Plan I} (ht : T.Valid) :
    MinimumHoles n T.rows (holes n T) := by
  have ⟨hl,hu⟩ := root_optimal hn T ht
  simp only [MinimumHoles,clear_size]
  exact ⟨hu,witness n T,hl⟩

theorem available (hn : ∀ i, 0 < n i) (s : Finset I) :
    ∃ A, MinimumHoles n s A := by
  have he := from_plan hn (Plan.ofList_valid s.toList s.nodup_toList)
  rw [Plan.ofList_rows,toList_toFinset] at he
  exact ⟨_,he⟩

end
end Frontier.Cut
