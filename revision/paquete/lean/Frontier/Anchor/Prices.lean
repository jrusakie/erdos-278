import Frontier.Anchor.Change
namespace Frontier.Anchor
open Finset Orbit
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
theorem decompose (h : Single n s d A) (hi : i ∈ s \ A) (hj : j ∈ A) (u : ℕ) :
    gain n s d d (number A) i 0 u =
      let f := letter n d (number A) (pack d d u 0)
      (f j * ∏ k ∈ A.erase j, f k) * ∏ k ∈ (s \ A).erase i, f k := by
  have hh : A ⊆ s.erase i := fun k hk =>
    mem_erase.mpr ⟨fun he => (mem_sdiff.mp hi).2 (he ▸ hk),h.subset hk⟩
  have he : s.erase i \ A = (s \ A).erase i := by
    ext k
    simp only [mem_sdiff,mem_erase,and_assoc]
  dsimp only [gain]
  rw [← prod_sdiff hh,he,mul_prod_erase _ _ hj,mul_comm]

theorem prices (h : Single n s d A) (hi : i ∈ s \ A) (hj : j ∈ A) :
    let r := rest n d
    let B := (s \ A).erase i
    let C := plain r (A.erase j)
    gain n s d d (number A) i 0 (number A i) = C * (r j * marked r B) ∧
    gain n s d d (number A) i 0 (number A j) = C * ((r j-1) * plain r B) := by
  have hi' := mem_sdiff.mp hi
  have he : number A i = 0 := dite_eq_right hi'.2
  have hg (k : I) (hk : k ∈ (s \ A).erase i) :=
    mem_sdiff.mp (mem_erase.mp hk).2
  have hk (k : I) (hl : k ∈ A.erase j) := mem_erase.mp hl
  have hx (k : I) (hl : k ∈ A) :
      letter n d (number A) (pack d d (number A i) 0) k = rest n d k := by
    rw [letter_eq h (h.subset hl) (small h i),ite_eq_right
      (different (i:=i) hl (fun he' => hi'.2 (he'.symm ▸ hl)))]
  have hy (k : I) (hl : k ∈ (s \ A).erase i) :
      letter n d (number A) (pack d d (number A i) 0) k = rest n d k - 1 := by
    rw [letter_eq h (hg k hl).1 (small h i),ite_eq_left (he.trans (show number A k = 0 from dite_eq_right (hg k hl).2).symm)]
  have ht (k : I) (hl : k ∈ s) (hm : k ≠ j) :
      letter n d (number A) (pack d d (number A j) 0) k = rest n d k := by
    rw [letter_eq h hl (small h j),ite_eq_right (Ne.symm (different hj hm))]
  dsimp only [plain,marked]
  rw [decompose h hi hj,decompose h hi hj]
  dsimp only
  rw [hx j hj,prod_congr rfl (fun k hl => hx k (hk k hl).2),prod_congr rfl hy,
    letter_eq h (h.subset hj) (small h j),ite_eq_left rfl,
    prod_congr rfl (fun k hl => ht k (h.subset (hk k hl).2) (hk k hl).1),
    prod_congr rfl (fun k hl => ht k (hg k hl).1 (fun h' => (hg k hl).2 (h'.symm ▸ hj)))]
  constructor <;> ac_rfl

end
end Frontier.Anchor
