import Frontier.Six.Fixed

/-! Now a retained prefix may depend on the objective. All its
sample scores must still be realized by one full assignment. -/
namespace Frontier.Six
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {m : ℕ} {n a b x y : I → ℕ}
variable {S T U V : Finset I} {i j u v : I} {B : Finset (Finset I)} {C : List (I → ℕ)}
open Peel

def Adaptive (n : I → ℕ) (C : List (I → ℕ)) :=
  ∀ F : Finset (Finset I), ∀ w : Finset I → ℝ, (∀ s ∈ F, 0 ≤ w s) →
    ∃ x ∈ C, ∃ b, Conflict.Fits n 2 x b ∧ ∀ a, Peel.joint n a F w ≤ Peel.joint n b F w

def Pairs (n : I → ℕ) (C : List (I → ℕ)) :=
  ∀ F : Finset (Finset I), (∀ s ∈ F, s.card = 2) →
    ∃ x ∈ C, ∃ b, Conflict.Fits n 2 x b ∧
      ∀ a, (∑ s ∈ F, fraction n a s) ≤ ∑ s ∈ F, fraction n b s

def Preserves (n : I → ℕ) (C : List (I → ℕ)) :=
  ∀ a, ∃ x ∈ C, ∃ b, Conflict.Fits n 2 x b ∧ Compact.Nested n univ b a

omit [Fintype I] in
theorem pairs (h : Adaptive n C) : Pairs n C := by
  intro F _
  obtain ⟨x,hx,b,hb,he⟩ := h F (fun _ => 1) (fun _ _ => zero_le_one)
  exact ⟨x,hx,b,hb,fun a => by simpa only [Peel.joint,one_mul] using he a⟩

theorem preserves (hn : ∀ i, 0 < n i) (h : Pairs n C) : Preserves n C := by
  intro a
  obtain ⟨x,hx,b,hb,he⟩ := h (tests n a) (fun _ hs => two_only n a hs)
  exact ⟨x,hx,b,hb,(expose hn a b).mp (he a)⟩

theorem implements (hn : ∀ i, 0 < n i) (h : Preserves n C) : Adaptive n C := by
  intro F w hw
  obtain ⟨a,_,he⟩ := trials_universal hn F w hw
  obtain ⟨x,hx,b,hb,hs⟩ := h a
  exact ⟨x,hx,b,hb,fun c => (he c).trans (Peel.weighted hn hs F hw)⟩

theorem adaptive_iff (hn : ∀ i, 0 < n i) :
    (Adaptive n C ↔ Preserves n C) ∧ (Pairs n C ↔ Preserves n C) :=
  ⟨⟨fun h => preserves hn (pairs h),implements hn⟩,⟨preserves hn,fun h => pairs (implements hn h)⟩⟩

def blocks (m : ℕ) (C : List (I → ℕ)) :=
  (C.toFinset.image (major m)).filter fun S => S.card = m+1

def Cover (m : ℕ) (B : Finset (Finset I)) :=
  (∀ S ∈ B, S.card = m+1) ∧ ∀ i j : I, i ≠ j → ∃ S ∈ B, i ∈ S ∧ j ∈ S

theorem complete_pair (h : Shape m n) (he : i ≠ j) :
    ∃ S : Finset I, S.card = m+1 ∧ i ∈ S ∧ j ∈ S := by
  have hp := h.positive
  obtain ⟨S,hs,_,hc⟩ := exists_subsuperset_card_eq (subset_univ ({i,j} : Finset I))
    (by rw [card_pair he]; omega : ({i,j} : Finset I).card ≤ m+1)
    (by rw [card_univ,h.size]; omega)
  exact ⟨S,hc,hs (mem_insert_self _ _),hs (mem_insert_of_mem (mem_singleton_self _))⟩

theorem balanced (h : Shape m n) : Preserves n C ↔ Cover m (blocks m C) := by
  constructor
  · intro hc
    refine ⟨fun _ hs => (mem_filter.mp hs).2,?_⟩
    intro i j he
    obtain ⟨S,hs,hi,hj⟩ := complete_pair h he
    have hh := side_major hs
    have ho := unique h ((congrArg Finset.card hh).trans hs) (hh.symm ▸ hi) (hh.symm ▸ hj) he
    obtain ⟨x,hx,b,hb,ht⟩ := hc (label m (side S) i j)
    have hw : Only n b i j := fun u v huv hm =>
      ho u v huv (ht u (mem_univ _) v (mem_univ _) hm)
    obtain ⟨hm,hk⟩ := unique_side h hb hw
    exact ⟨major m x,mem_filter.mpr ⟨mem_image.mpr ⟨x,List.mem_toFinset.mpr hx,rfl⟩,hm⟩,hk⟩
  intro hc a
  obtain ⟨i,j,he,hm⟩ := unavoidable h a
  obtain ⟨S,hs,hi,hj⟩ := hc.2 i j he
  obtain ⟨hu,hh⟩ := mem_filter.mp hs
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  exact ⟨x,List.mem_toFinset.mp hx,_,label_fits h _ _ _,nested (unique h hh hi hj he) hm _⟩

theorem characterize (h : Shape m n) :
    (Adaptive n C ↔ Cover m (blocks m C)) ∧ (Pairs n C ↔ Cover m (blocks m C)) :=
  ⟨(adaptive_iff h.pos).1.trans (balanced h),(adaptive_iff h.pos).2.trans (balanced h)⟩

end
end Frontier.Six
