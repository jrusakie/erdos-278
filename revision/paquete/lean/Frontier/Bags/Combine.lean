import Frontier.Bags.Two

/-! Four distinct rows, an explicit upper certificate and joint witness.
The separate answers on two overlapping triples cannot be glued by
subtracting the optimum on the overlap. -/
namespace Frontier.Bags
open Finset Six Peel
open scoped Classical
noncomputable section

theorem first_three : inevitable all4 70 := by
  intro a
  by_cases h : a 0 % 2 = a 1 % 2
  · exact ⟨0,1,by decide,h,by decide⟩
  by_cases k : a 0 % 2 = a 2 % 2
  · exact ⟨0,2,by decide,k,by decide⟩
  have hh : a 1 % 2 = a 2 % 2 := by omega
  exact ⟨1,2,by decide,hh,by decide⟩

theorem joined : Best all4 (239/630) ∧ fraction all4 hits4 univ = 239/630 := by
  have hn : ∀ i, 0 < all4 i := by decide
  have hm : Only all4 hits4 1 2 := by unfold Only Meets Nat.ModEq; decide
  have he := (paid hn first_three hits4).2.mpr ⟨1,2,by decide,by decide,hm⟩
  have hv : Six.cap all4 70 = 239/630 := by norm_num [Six.cap,Fin.sum_univ_succ,all4,Fin.succ]
  rw [← hv]
  refine ⟨⟨⟨_,he.symm⟩,?_⟩,he⟩
  rintro _ ⟨a,rfl⟩
  exact (paid hn first_three a).1

theorem incompatible (b c : Fin 3 → ℕ) (hb : fraction left3 b univ = 204/630)
    (hc : fraction right3 c univ = 138/630) :
    b 1 % 2 = b 2 % 2 ∧ c 0 % 2 ≠ c 1 % 2 := by
  have hp : ∀ i, 0 < left3 i := by decide
  have hq : ∀ i, 0 < right3 i := by decide
  constructor
  · by_contra ht
    have hu : b 0 % 2 = b 1 % 2 ∨ b 0 % 2 = b 2 % 2 := by omega
    rcases hu with hu|hu
    · have h := (meeting (i:=0) (j:=1) (a:=b) hp (by decide) hu).1
      rw [hb,show pair left3 0 1 = 30 by decide] at h
      norm_num [Six.cap,Fin.sum_univ_succ,left3,Fin.succ] at h
    have h := (meeting (i:=0) (j:=2) (a:=b) hp (by decide) hu).1
    rw [hb,show pair left3 0 2 = 42 by decide] at h
    norm_num [Six.cap,Fin.sum_univ_succ,left3,Fin.succ] at h
  intro ht
  have h := (meeting (i:=0) (j:=1) (a:=c) hq (by decide) ht).1
  rw [hc,show pair right3 0 1 = 70 by decide] at h
  norm_num [Six.cap,Fin.sum_univ_succ,right3,Fin.succ] at h

theorem false_subtraction {x y z u : ℝ} (hl : Best left3 x) (hr : Best right3 y)
    (hs : Best shared2 z) (hu : Best all4 u) : u - (x+y-z) = 5/630 := by
  rw [hl.unique locals.1,hr.unique locals.2.1,hs.unique locals.2.2,hu.unique joined.1]
  norm_num

end
end Frontier.Bags
