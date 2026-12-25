import Frontier.Anchor.Spare

/-! Conditional gain from one low letter of a row. A collision with
a strong anchor strictly decreases this gain on every high slice. -/
namespace Frontier.Anchor
open Finset Orbit
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}

def gain (n : I → ℕ) (s : Finset I) (d q : ℕ) (a : I → ℕ) (i : I) (z u : ℕ) :=
  ∏ k ∈ s.erase i, letter n d a (pack d q u z) k

theorem strict (hp : Private n s d) (h : Block n s d q A)
    (hj : j ∈ A) (hn : i ≠ j) {u w : ℕ} (hu : u ≡ a j [MOD q])
    (hw : EmptyAt A a q w)
    (ht : Strong (rest n d) (users ((others n s d q A).erase i) a q w) j) (z : ℕ) :
    gain n s d q a i z u < gain n s d q a i z w := by
  have he : users ((others n s d q A).erase i) a q w ⊆ s.erase i :=
    (filter_subset _ _).trans (erase_subset_erase i (filter_subset _ _))
  have ho : j ∉ users ((others n s d q A).erase i) a q w :=
    fun hm => (mem_filter.mp (mem_erase.mp (mem_filter.mp hm).1).2).2.2 hj
  refine compare he (mem_erase.mpr ⟨hn.symm,h.subset hj⟩) ho ht ?_ ?_ ?_ ?_ ?_ ?_
  · rw [at_anchor hp h hj,ite_eq_left hu]
  · rw [at_anchor hp h hj,ite_eq_right (hw.2 j hj)]
  · intro k _
    unfold letter
    split <;> omega
  · intro k _
    unfold letter
    split <;> omega
  · intro k hk he' _
    obtain ⟨hki,hks⟩ := mem_erase.mp hk
    by_cases ha : k ∈ A
    · rw [at_anchor hp h ha,at_anchor hp h ha,ite_eq_right (hw.2 k ha)]
      split <;> omega
    rcases h.slots k hks with hm|hc
    · have hnot : ¬pack d q w z ≡ a k [MOD low n d k] := by
        intro heq
        have hx := (heq.of_dvd hm).symm.trans (pack_left hp.dpos h.divides _ _)
        exact he' (mem_filter.mpr ⟨mem_erase.mpr ⟨hki,mem_filter.mpr ⟨hks,hm,ha⟩⟩,
          Eq.trans hx (Nat.mod_eq_of_lt hw.1)⟩)
      simp only [letter,ite_eq_right hnot]
      split <;> omega
    exact (elsewhere hp h hc u w z a).le
  intro k hk
  have := hp.large k (mem_erase.mp hk).2
  unfold letter
  split <;> omega

end
end Frontier.Anchor
