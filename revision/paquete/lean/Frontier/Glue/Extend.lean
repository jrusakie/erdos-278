import Frontier.Glue.Walk

/-! Impose all congruences from old vertices, including those from
walks that go through as yet unassigned vertices. -/
namespace Frontier.Glue
open Finset
open scoped Classical
noncomputable section

variable {V : Type*}
variable {E : Edges V} {s : Finset V} {f : V → ℕ} {u v x : V} {M m n a b : ℕ}

theorem reconcile (h : Bounds E M) (hs : PartialFit E s f) (hu : u ∈ s) (hv : v ∈ s)
    (w : Walk E u x m a) (l : Walk E v x n b) :
    f u + a ≡ f v + b [MOD m.gcd n] := by
  have he := hs u hu v hv _ _ (w.join l.back)
  have hc := (cancels (walk_bounds h l).1 b).of_dvd (Nat.gcd_dvd_right m n)
  apply Nat.ModEq.add_right_cancel' (opposite n b)
  rw [Nat.add_assoc,Nat.add_assoc]
  apply he.trans
  simpa only [add_zero] using hc.symm.add_left (f v)

def asks (E : Edges V) (s : Finset V) (f : V → ℕ) (x : V) (z : ℕ × ℕ) :=
  ∃ u ∈ s, ∃ a, Walk E u x z.1 a ∧ f u + a ≡ z.2 [MOD z.1]

theorem extend_one (h : Bounds E M) (hs : PartialFit E s f) (x : V) :
    ∃ b, ∀ u ∈ s, ∀ m a, Walk E u x m a → f u + a ≡ b [MOD m] := by
  let T := (range (M+1) ×ˢ range (M+1)).filter (asks E s f x)
  let r (z : ℕ × ℕ) := max z.1 1
  have he (z : ℕ × ℕ) (hz : z ∈ T) : r z = z.1 := by
    obtain ⟨_,_,_,w,_⟩ := (mem_filter.mp hz).2
    exact max_eq_left (walk_bounds h w).1
  have hh (i : ℕ × ℕ) (hi : i ∈ T) (j : ℕ × ℕ) (hj : j ∈ T) :
      i.2 ≡ j.2 [MOD (r i).gcd (r j)] := by
    rw [he i hi,he j hj]
    obtain ⟨u,hu,a,w,hw⟩ := (mem_filter.mp hi).2
    obtain ⟨v,hv,b,l,hl⟩ := (mem_filter.mp hj).2
    exact (hw.symm.of_dvd (Nat.gcd_dvd_left _ _)).trans
      ((reconcile h hs hu hv w l).trans (hl.of_dvd (Nat.gcd_dvd_right _ _)))
  obtain ⟨b,hb⟩ := Compact.simultaneous (n := r) (s := T) (b := Prod.snd)
    (fun z => by unfold r; omega) hh
  refine ⟨b,?_⟩
  intro u hu m a w
  have ⟨hm,hM⟩ := walk_bounds h w
  let z := (m,(f u+a)%m)
  have hz : z ∈ T := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hM),?_⟩,
      u,hu,a,w,(Nat.mod_modEq _ _).symm⟩
    exact mem_range.mpr ((Nat.mod_lt _ hm).trans_le (Nat.le_succ_of_le hM))
  have hl := hb z hz
  rw [he z hz] at hl
  exact (Nat.mod_modEq _ _).symm.trans hl.symm

end
end Frontier.Glue
