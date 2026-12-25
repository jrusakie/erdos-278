import Frontier.Seal.Marker

/-! Reading markers turns the recovered permutation of cells into
preservation of the entire pattern of congruences. -/
namespace Frontier.Seal
open Finset Orbit Menu
open scoped Classical
noncomputable section
variable {s t u : Finset ℕ} {a b c : Vector} {d k : ℕ}

def red (hd : 0 < d) (x : ℕ) : Fin d := ⟨x%d,Nat.mod_lt _ hd⟩

theorem red_low (hd : 0 < d) (x : ℕ) {e : ℕ} (he : e ∣ d) :
    (red hd x).val ≡ x [MOD e] := (Nat.mod_modEq x d).of_dvd he

theorem detect (hs : Private Family.size s d) (hm : Marked s d a)
    {f : Fin d ≃ Fin d} (hf : ∀ i, Balance.vec s d c (f i) = Balance.vec s d a i)
    (x y : Fin d) (e : ℕ) (he : e ∣ d) :
    (x.val ≡ y.val [MOD e] ↔ (f x).val ≡ (f y).val [MOD e]) := by
  obtain ⟨m,hi,hl,hz⟩ := hm e he _ (Nat.mod_lt x.val (Nat.pos_of_dvd_of_pos he hs.dpos))
  have hr (u : Fin d) : (u.val ≡ x.val % e [MOD e] ↔ (f u).val ≡ c m [MOD e]) := by
    have hh := (hear (a := a) (b := c) hs u.isLt (f u).isLt).mp (hf u).symm m hi
    rwa [show (Family.size m).gcd d = e from hl,hz] at hh
  have hx := (hr x).mp (Nat.mod_modEq x.val e).symm
  exact ⟨fun h => hx.trans ((hr y).mp (h.symm.trans (Nat.mod_modEq _ e).symm)).symm,
    fun h => (Nat.mod_modEq _ e).symm.trans ((hr y).mpr (h.symm.trans hx)).symm⟩

theorem read (hs : Private Family.size s d) (hm : Marked s d a)
    (hi : Barrier.Independent t) (hd : Disjoint s (Balance.rows d t))
    (h : Balance.Match s t hs.dpos a b c) :
    Same (low d) (s ∪ Balance.rows d t) (stitch s a b) c := by
  obtain ⟨f,hf,hb⟩ := h
  let y (i : ℕ) := red hs.dpos (stitch s a b i)
  have he (i) (hi' : i ∈ s ∪ Balance.rows d t) : (f (y i)).val ≡ c i [MOD low d i] := by
    rcases mem_union.mp hi' with hi'|hi'
    · apply ((hear (a := a) (b := c) hs (y i).isLt (f (y i)).isLt).mp (hf (y i)).symm i hi').mp
      unfold y stitch
      rw [ite_eq_left hi']
      exact red_low hs.dpos _ (Nat.gcd_dvd_right _ _)
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi'
    have hne : d*p ∉ s := disjoint_right.mp hd (mem_image_of_mem _ hp)
    rw [show low d (d*p) = d from (Balance.low hs.dpos (hi.large _ hp)).2.1]
    have hy : y (d*p) = Balance.places hs.dpos b p := by
      unfold y stitch
      rw [ite_eq_right hne]
      rfl
    rw [hy,← hb p hp]
    exact Nat.mod_modEq _ _
  intro i hi j hj e h₁ h₂
  have hdiv : e ∣ d := h₁.trans (Nat.gcd_dvd_right _ _)
  have hx := red_low hs.dpos (stitch s a b i) hdiv
  have hy := red_low hs.dpos (stitch s a b j) hdiv
  have h₃ := (he i hi).of_dvd h₁
  have h₄ := (he j hj).of_dvd h₂
  have h₅ := detect hs hm hf (y i) (y j) e hdiv
  exact ⟨fun h => h₃.symm.trans ((h₅.mp (hx.trans (h.trans hy.symm))).trans h₄),
    fun h => hx.symm.trans ((h₅.mpr (h₃.trans (h.trans h₄.symm))).trans hy)⟩

end
end Frontier.Seal
