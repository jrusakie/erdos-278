import Frontier.Peel.Color

/-! A code for aligned intervals of arbitrary integer lengths. At each
extension specify the new row and one previously placed endpoint, using
the new row itself to mean zero. The code need only preserve disjointness. -/
namespace Frontier.Peel
open Finset
open scoped Classical
noncomputable section

def grid (w x : ℕ) := (x+w-1)/w*w

theorem grid_spec {w x y : ℕ} (hw : 0 < w) (h : x ≤ y) (hy : w ∣ y) :
    w ∣ grid w x ∧ x ≤ grid w x ∧ grid w x ≤ y := by
  have ha := Nat.div_add_mod (x+w-1) w
  have hb := Nat.mod_lt (x+w-1) hw
  have hc : (x+w-1)/w < y/w+1 :=
    (Nat.div_lt_iff_lt_mul hw).mpr (by rw [Nat.succ_mul,Nat.div_mul_cancel hy]; omega)
  unfold grid
  refine ⟨dvd_mul_left _ _,?_,?_⟩
  · rw [Nat.mul_comm]; omega
  · exact (Nat.mul_le_mul_right w (Nat.le_of_lt_succ hc)).trans_eq (Nat.div_mul_cancel hy)

variable {I : Type*}

def tip (w a : I → ℕ) (i j : I) := if i = j then 0 else a j + w j

def append (w : I → ℕ) (e : I × I) (a : I → ℕ) :=
  Function.update a e.1 (grid (w e.1) (tip w a e.1 e.2))

def layouts (w : I → ℕ) : ℕ → Finset I → Finset (I → ℕ)
  | 0, _ => {fun _ => 0}
  | m+1, s => (s ×ˢ s).biUnion fun e => (layouts w m (s.erase e.1)).image (append w e)

theorem layouts_size (w : I → ℕ) (m : ℕ) {s : Finset I} {r : ℕ} (h : s.card ≤ r) :
    (layouts w m s).card ≤ r^(2*m) := by
  induction m generalizing s with
  | zero => simp [layouts]
  | succ m ih =>
    rw [layouts]
    apply card_biUnion_le.trans
    have hu : ∀ e ∈ s ×ˢ s, ((layouts w m (s.erase e.1)).image (append w e)).card ≤ r^(2*m) :=
      fun e _ => card_image_le.trans (ih ((card_le_card (erase_subset _ s)).trans h))
    apply (sum_le_sum hu).trans
    rw [sum_const,smul_eq_mul,card_product,Nat.mul_succ,Nat.add_comm,pow_add,sq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h h)

def Earlier (w b a : I → ℕ) (s : Finset I) : Prop :=
  (∀ i ∈ s, a i ≤ b i ∧ w i ∣ a i) ∧
  ∀ i ∈ s, ∀ j ∈ s, b i + w i ≤ b j → a i + w i ≤ a j

variable {w a b : I → ℕ} {s : Finset I} {i : I}

theorem last_tip (hw : ∀ i, 0 < w i) (hi : i ∈ s) (h : Earlier w b a (s.erase i)) :
    ∃ j ∈ s, tip w a i j ≤ b i ∧ ∀ k ∈ s, b k + w k ≤ b i → a k + w k ≤ tip w a i j := by
  let V := s.filter (fun k => b k + w k ≤ b i)
  by_cases hv : V.Nonempty
  · obtain ⟨j,hj,hm⟩ := exists_max_image V (fun k => a k + w k) hv
    obtain ⟨ht,hl⟩ := mem_filter.mp hj
    have he : i ≠ j := by rintro rfl; have := hw i; omega
    refine ⟨j,ht,?_⟩
    rw [tip,ite_eq_right he]
    exact ⟨(Nat.add_le_add_right (h.1 j (mem_erase.mpr ⟨he.symm,ht⟩)).1 _).trans hl,
      fun k hk ha => hm k (mem_filter.mpr ⟨hk,ha⟩)⟩
  · refine ⟨i,hi,by simp [tip],?_⟩
    intro k hk he
    exact (hv ⟨k,mem_filter.mpr ⟨hk,he⟩⟩).elim

end
end Frontier.Peel
