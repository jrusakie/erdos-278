import Frontier.Hybrid.Compress

/-! A bounded list of natural tuples. The caps do not depend on the
size of any modulus. -/
namespace Frontier.Hybrid
open Finset
variable {I : Type*} [LinearOrder I]
variable {n b c : I → ℕ} {d : ℕ} {t : Finset I} {x y : Fin d} {e : I × I}
variable {a a' u v : I → ℕ} {S : Finset I} {q : ℕ}

def limited (S : Finset I) (q : ℕ) :=
  Compact.generate (fun _ => q) (S.sort (· ≤ ·)) q

omit [LinearOrder I] in
theorem weight_pos (S : Finset I) (a : I → ℕ) : 0 < weight S a :=
  prod_pos fun _ _ => Nat.succ_pos _

theorem limited_cover (h : weight S a ≤ q) :
    ∃ b ∈ limited S q, ∀ i ∈ S, b i = a i := by
  have ha (i) (hi : i ∈ S) : a i < q := by
    unfold weight at h
    rw [← mul_prod_erase _ _ hi] at h
    exact (Nat.le_mul_of_pos_right (a i+1) (weight_pos (S.erase i) a)).trans h
  obtain ⟨b,hb,hb'⟩ := Compact.generate_complete (u := fun _ => q) (a := a)
    (S.sort (· ≤ ·)) (sort_nodup _ _) (q := q)
    (fun i hi => ha i (by simpa using hi)) (by rw [sort_toFinset]; exact h)
  exact ⟨b,hb,fun i hi => hb' i (by simpa using hi)⟩

omit [LinearOrder I] in
theorem weight_eq (h : ∀ i ∈ S, a' i = a i) : weight S a' = weight S a :=
  prod_congr rfl fun i hi => congrArg (· + 1) (h i hi)

theorem cost_eq (hn : ∀ i, 0 < n i)
    (ha : ∀ i ∈ anchors n t d, a' i = a i)
    (hu : ∀ i ∈ users n t d b x \ anchors n t d, u i = v i) :
    cost n t d b a' x u = cost n t d b a x v := by
  have hh : ∀ i ∈ users n t d b x, stitch (anchors n t d) a' u i = stitch (anchors n t d) a v i := by
    intro i hi
    unfold stitch
    split
    · next he => exact ha i he
    · next he => exact hu i (mem_sdiff.mpr ⟨hi,he⟩)
  have he := agree (rest n d) _ hh 1
  have ht : users n t d b x ⊆ t := filter_subset _ _
  rw [cost,cost,Layered.stretch (Cut.positive hn d) ht,Layered.stretch (Cut.positive hn d) ht,
    clear_size,clear_size,he]

theorem grid (hn : ∀ i, 0 < n i) {Y : Fin d → I → ℕ} (h : Fits n t d b a Y) :
    ∃ a' ∈ limited (anchors n t d) (2^(shared n t d b).card),
      ∀ x : Fin d, ∃ u ∈ limited (users n t d b x \ anchors n t d)
        (2^((shared n t d b).card + (privateEdges n t d b x).card) / weight (anchors n t d) a'),
        cost n t d b a' x u = cost n t d b a x (Y x) := by
  obtain ⟨a',ha',ha⟩ := limited_cover h.1
  refine ⟨a',ha',fun x => ?_⟩
  rw [weight_eq ha]
  have hc := (Nat.le_div_iff_mul_le (weight_pos (anchors n t d) a)).mpr
    ((Nat.mul_comm _ _).trans_le (h.2 x))
  obtain ⟨u,hu,he⟩ := limited_cover hc
  exact ⟨u,hu,cost_eq hn ha he⟩

end Frontier.Hybrid
