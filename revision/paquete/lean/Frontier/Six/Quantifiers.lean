import Frontier.Six.Cover
import Frontier.Six.Crossing

/-! Exact minimum numbers of parity prefixes for the two orders
of quantification. Both measure the same nonnegative objectives. -/
namespace Frontier.Six
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {m : ℕ} {n a b x y : I → ℕ}
variable {S T U V : Finset I} {i j u v : I} {B : Finset (Finset I)} {C : List (I → ℕ)}

def codes (B : Finset (Finset I)) := B.toList.map side

theorem decoded (hc : Cover m B) : blocks m (codes B) = B := by
  ext S
  constructor
  · intro hs
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hs).1
    obtain ⟨A,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    have ht := mem_toList.mp ha
    rwa [side_major (hc.1 A ht)]
  intro hs
  have he := hc.1 S hs
  exact mem_filter.mpr ⟨mem_image.mpr ⟨side S,List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨S,mem_toList.mpr hs,rfl⟩),side_major he⟩,he⟩

theorem upper (h : Shape m n) : ∃ C, Adaptive n C ∧ C.length ≤ 6 := by
  obtain ⟨B,hb,hc⟩ := six h
  refine ⟨codes B,(characterize h).1.mpr ?_,?_⟩
  · rwa [decoded hb]
  rwa [codes,List.length_map,length_toList]

theorem lower (h : Shape m n) (hm : 7 ≤ m) (hc : Pairs n C) : 6 ≤ C.length :=
  (need_six h ((characterize h).2.mp hc) hm).trans ((card_le_card (filter_subset _ _)).trans
    (card_image_le.trans (List.toFinset_card_le _)))

theorem exponential (m : ℕ) : 2^m ≤ (2*m+1).choose (m+1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.choose_symm_half,show 2*(m+1)+1 = (2*m+1)+2 by omega]
    refine le_trans ?_ (Nat.choose_le_succ (2*m+1+1) (m+1))
    rw [Nat.choose_succ_succ' (2*m+1) m,Nat.choose_symm_half,pow_succ]
    rw [Nat.choose_symm_half] at ih
    omega

theorem quantifiers (h : Shape m n) (hm : 7 ≤ m) :
    (∃ C, Fixed n C ∧ C.length = (2*m+1).choose (m+1)) ∧
    (∀ C, Fixed n C → (2*m+1).choose (m+1) ≤ C.length) ∧
    2^m ≤ (2*m+1).choose (m+1) ∧
    (∃ C, Adaptive n C ∧ C.length = 6) ∧ (∀ C, Pairs n C → 6 ≤ C.length) := by
  obtain ⟨hf,hs,hh⟩ := fixed_minimum h
  obtain ⟨C,hC,hc⟩ := upper h
  exact ⟨⟨_,hf,hs⟩,hh,exponential m,⟨C,hC,le_antisymm hc (lower h hm (pairs hC))⟩,
    fun _ => lower h hm⟩

end
end Frontier.Six
