import Frontier.Compact.Short

/-! A finite generator under a product budget. All functions called by
the generator have executable definitions. -/
namespace Frontier.Compact
open Finset
variable {I : Type*} [LinearOrder I]

def generate (u : I → ℕ) : List I → ℕ → List (I → ℕ)
  | [], _ => [fun _ => 0]
  | i::l, q => (List.range (min q (u i))).flatMap fun j =>
      (generate u l (q/(j+1))).map fun b => Function.update b i j

theorem generate_complete {u a : I → ℕ} (l : List I) (hl : l.Nodup) {q : ℕ}
    (hu : ∀ i ∈ l, a i < u i) (hq : (∏ i ∈ l.toFinset, (a i+1)) ≤ q) :
    ∃ b ∈ generate u l q, ∀ i ∈ l, b i = a i := by
  induction l generalizing q with
  | nil => exact ⟨_,List.mem_singleton_self _,by simp⟩
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons,prod_insert (by simpa using hi),Nat.mul_comm] at hq
    have hh : 0 < ∏ j ∈ l.toFinset, (a j + 1) := prod_pos fun _ _ => Nat.succ_pos _
    have hj : a i < q := le_trans (Nat.le_mul_of_pos_left _ hh) hq
    obtain ⟨b,hb,hb'⟩ := ih hl (fun j h => hu j (List.mem_cons_of_mem _ h))
      ((Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr hq)
    refine ⟨Function.update b i (a i),?_,?_⟩
    · rw [generate,List.mem_flatMap]
      exact ⟨a i,List.mem_range.mpr (lt_min hj (hu i List.mem_cons_self)),
        List.mem_map.mpr ⟨b,hb,rfl⟩⟩
    · intro j h
      rcases List.mem_cons.mp h with rfl|hm
      · exact Function.update_self _ _ _
      · rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hm),hb' j hm]

omit [LinearOrder I] in
theorem cheaper {D E : Finset (I × I)} {a : I → ℕ} (h : Cheap D a) (he : D ⊆ E) :
    Cheap E a := by
  intro S
  apply (h S).trans
  apply Nat.pow_le_pow_right (by decide)
  exact card_le_card fun _ h => in_incident.mpr ⟨he (in_incident.mp h).1,(in_incident.mp h).2⟩

variable [Fintype I] {n a : I → ℕ}

def small (n a : I → ℕ) : Bool :=
  let D := apart n univ a
  decide ((∀ i ∈ (univ : Finset I), a i < cap n univ i) ∧
    ∀ S ∈ (univ : Finset I).powerset,
      (∏ i ∈ S, (a i+1)) ≤ 2^(D.filter fun e => e.1 ∈ S ∨ e.2 ∈ S).card)

theorem is_small (n a : I → ℕ) :
    small n a = true ↔ (∀ i, a i < cap n univ i) ∧ Cheap (apart n univ a) a := by
  simp only [small,decide_eq_true_eq,mem_univ,forall_true_left,mem_powerset,
    subset_univ,Cheap]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro S
  have hh : ((apart n univ a).filter fun e => e.1 ∈ S ∨ e.2 ∈ S) =
      incident (apart n univ a) S := by
    ext e
    rw [mem_filter,in_incident]
  rw [hh]

theorem small_improves (hn : ∀ i, 0 < n i) (a : I → ℕ) :
    ∃ b, small n b = true ∧ (area n univ a).card ≤ (area n univ b).card := by
  obtain ⟨b,hb,hc,hd,_⟩ := shrink hn univ a
  refine ⟨b,(is_small _ _).mpr ⟨hc,cheaper hd ?_⟩,transfer hn hb⟩
  intro e he
  obtain ⟨hm,hg⟩ := mem_filter.mp he
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hm).1
  exact mem_filter.mpr ⟨hm,fun h => hg (hb _ h₁ _ h₂ h)⟩

def trials (n : I → ℕ) : List (I → ℕ) :=
  (generate (cap n univ) (univ.sort (· ≤ ·)) (2^(pairs n univ).card)).filter (small n)

theorem in_trials (h : small n a = true) : a ∈ trials n := by
  apply List.mem_filter.mpr
  refine ⟨?_,h⟩
  obtain ⟨hc,hd⟩ := (is_small _ _).mp h
  have he : Cheap (pairs n univ) a := cheaper hd (filter_subset _ _)
  obtain ⟨b,hb,hh⟩ := generate_complete (u := cap n univ) (a := a)
    (univ.sort (· ≤ ·)) (sort_nodup _ _) (q := 2^(pairs n univ).card)
    (fun i _ => hc i) (by rw [sort_toFinset]; exact whole _ he _)
  have heq : b = a := funext fun i => hh i (by simp)
  rwa [← heq]

end Frontier.Compact
