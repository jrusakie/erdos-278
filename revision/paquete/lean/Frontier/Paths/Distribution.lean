import Frontier.Paths.Translate

/-! Negative comparisons and positive comparisons at the same
time. This is a closure theorem for the path test, not the method
used to evaluate an optimum. -/
namespace Frontier.Paths
open Finset Peel Conflict
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c x y : I → ℕ} {S T U V W : Finset I}
variable {E F H K : Edges I} {i j k u v : I} {d e f : ℕ}
variable [Fintype I]

theorem divide (n : I → ℕ) (S : Finset I) (a : I → ℕ) (F K : Edges I) (e : I × I) :
    (solutions n S a (insert e F) K).card + (solutions n S a F (insert e K)).card =
    (solutions n S a F K).card := by
  refine Eq.trans ?_ (card_filter_add_card_filter_not (s:=solutions n S a F K)
    (fun z => e ∈ graph n (val z)))
  congr 2
  · ext z
    simp only [mem_solutions,mem_filter,insert_subset_iff]
    tauto
  ext z
  simp only [mem_solutions,mem_filter,forall_mem_insert]
  tauto

theorem Test.counts (hn : ∀ i, 0 < n i) (h : Test n E S a b)
    (hf : F ⊆ E) (hk : K ⊆ E) :
    (solutions n S a F K).card = (solutions n S b F K).card := by
  induction K using Finset.induction_on generalizing F with
  | empty =>
    apply card_pos_eq hn
    rw [live hn,live hn]
    exact (test_positive hn).mp h _ hf
  | @insert e K _ ih =>
    obtain ⟨he,hK⟩ := insert_subset_iff.mp hk
    have hh := divide n S a F K e
    rw [ih (insert_subset he hf) hK,ih hf hK] at hh
    exact Nat.add_left_cancel (hh.trans (divide n S b F K e).symm)

def multiplicity (n : I → ℕ) (E : Edges I) (S : Finset I) (a : I → ℕ) (H : Edges I) :=
  ((univ : Finset (Box n)).filter fun z =>
    Pinned S a z ∧ outcome n E (val z) = H).card

theorem exact_count (hh : H ⊆ E) :
    multiplicity n E S a H = (solutions n S a H (E \ H)).card := by
  unfold multiplicity
  congr 1
  ext z
  rw [mem_filter,and_iff_right (mem_univ _),mem_solutions]
  refine and_congr_right fun _ => ?_
  constructor
  · intro he
    rw [← he]
    exact ⟨inter_subset_right,fun _ hf hg =>
      (mem_sdiff.mp hf).2 (mem_outcome.mpr ⟨(mem_sdiff.mp hf).1,hg⟩)⟩
  rintro ⟨hf,hk⟩
  refine Subset.antisymm ?_ (subset_inter hh hf)
  intro e he
  obtain ⟨he,hg⟩ := mem_outcome.mp he
  exact by_contra fun ht => hk e (mem_sdiff.mpr ⟨he,ht⟩) hg

theorem Test.multiplicities (hn : ∀ i, 0 < n i) (h : Test n E S a b) (H : Edges I) :
    multiplicity n E S a H = multiplicity n E S b H := by
  by_cases hh : H ⊆ E
  · rw [exact_count hh,exact_count hh]
    exact h.counts hn hh sdiff_subset
  have he (z : Box n) : outcome n E (val z) ≠ H :=
    fun ht => hh (ht ▸ (inter_subset_left : outcome n E (val z) ⊆ E))
  simp [multiplicity,he]

end
end Frontier.Paths
