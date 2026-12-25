import Frontier.Distinct.Cover
import Frontier.Distinct.Test
import Frontier.Distinct.Mass
import Frontier.Rigid

namespace Frontier.Detection
open Finset Grid
open scoped Classical
noncomputable section

def spare (d : ℕ) := (levels d).card * (alphabet d).card + 1

variable {C : Type} [DecidableEq C] [Fintype C]
variable {p a c : C → ℕ} {P d : ℕ} {v u : Vector} {b : Ink}

theorem small {k Q : ℕ} (h : spare d * k < Q) : k < Q :=
  (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans_lt h

theorem mark_all (hd : 0 < d) (hp : ∀ i, 1 < p i)
    (hh : spare d * total d p a v < size p) (hm : mass d v = mass d u)
    (he : total d p c u = total d p a v)
    (hr : (menu d v a).score d p a v Prod.snd ≤ (menu d v a).score d p c u b) :
    labels d u ⊆ (labels d v).image (move b) := by
  have hB := menu_valid hd (small hh)
  have hl : (menu d v a).rows ⊆ alphabet d :=
    mem_powerset.mp ((mem_catalogue hd).mpr hB.1)
  have hw : (levels d).card * (menu d v a).rows.card ≤ spare d :=
    (Nat.mul_le_mul_left _ (card_le_card hl)).trans (Nat.le_succ _)
  rw [target hd (small hh),hm] at hr
  apply cover_all hd hp hB _ hr
  rw [he]
  exact (Nat.mul_le_mul_right _ hw).trans_lt hh

theorem preserve (hd : 0 < d) (hp : ∀ i, 1 < p i)
    (hc : Optimal d p c u) (hu : (live d u).Nonempty)
    (hh : spare d * total d p a v < size p) (hm : mass d v = mass d u)
    (he : total d p c u = total d p a v)
    (hr : (menu d v a).score d p a v Prod.snd ≤ (menu d v a).score d p c u b)
    (hl : (labels d v).card ≤ (labels d u).card) :
    Set.InjOn (move b) (↑(labels d v)) ∧
    ∀ e ∈ levels d, ∀ i, move b (cell e (a i)) = cell e (c i) := by
  have ht := mark_all hd hp hh hm he hr
  have hi : Set.InjOn (move b) (↑(labels d v)) :=
    card_image_iff.mp (Nat.le_antisymm card_image_le (hl.trans (card_le_card ht)))
  refine ⟨hi,?_⟩
  rw [target hd (small hh),hm] at hr
  intro e h₀ i
  obtain ⟨j,_,hj,hj'⟩ := tight hd hp (menu_valid hd (small hh)) hr hi ht h₀ (hits_live hp hc hu i)
  have hw : cell j.1 (a i) = j := (mem_filter.mp (hj' i rfl)).2
  have hje : j.1 = e := congrArg Prod.fst hj
  rw [hje] at hw
  rw [hw,hj]

theorem identifies (hd : 0 < d) (hp : ∀ i, 1 < p i) (hlarge : ∀ i, 4*mass d v+1 < p i)
    (ha : Optimal d p a v) (hc : Optimal d p c u)
    (hv : (live d v).Nonempty) (hu : (live d u).Nonempty)
    (hh : spare d * total d p a v < size p) (hm : mass d v = mass d u)
    (he : total d p c u = total d p a v)
    (hi : Set.InjOn (move b) (↑(labels d v)))
    (hk : ∀ e ∈ levels d, ∀ i, move b (cell e (a i)) = cell e (c i)) :
    Equivalent d v u := by
  let f := fun z => (move b (cell d z)).2
  have h₀ : d ∈ levels d := (mem_levels hd).mpr (dvd_refl _)
  have hx (i : C) : c i = f (a i) :=
    (Nat.mod_eq_of_lt (hc.1 i)).symm.trans (congrArg Prod.snd (hk d h₀ i)).symm
  have hz : total d p a v < size p := small hh
  have hz' : total d p c u < size p := he.trans_lt hz
  have hκ (e : ℕ) (hl : e ∣ d) (x : ℕ) (hx' : x ∈ live d v) :
      move b (cell e x) = cell e (f x) := by
    obtain ⟨i,rfl⟩ := supplied hz hx'
    rw [← hx, hk e ((mem_levels hd).mpr hl)]
  have heq (x : ℕ) (hx' : x ∈ live d v) (y : ℕ) (hy : y ∈ live d v) (e : ℕ) (hl : e ∣ d) :
      x ≡ y [MOD e] ↔ f x ≡ f y [MOD e] := by
    have hz₀ := hκ e hl x hx'
    have hz₁ := hκ e hl y hy
    constructor
    · intro he'
      have hxy : cell e x = cell e y := Prod.ext rfl he'
      exact congrArg Prod.snd (hz₀.symm.trans ((congrArg (move b) hxy).trans hz₁))
    · intro h'
      have hf : cell e (f x) = cell e (f y) := Prod.ext rfl h'
      have hl' := (mem_levels hd).mpr hl
      exact congrArg Prod.snd (hi (mem_labels hl' hx') (mem_labels hl' hy)
        (hz₀.trans (hf.trans hz₁.symm)))
  have carry : Carries d v u f := by
    refine ⟨⟨?_,?_,?_⟩,fun x h₁ y h₂ e hl => (heq x h₁ y h₂ e hl).mp⟩
    · intro z hzv
      obtain ⟨i,rfl⟩ := supplied hz hzv
      rw [← hx]
      exact hits_live hp hc hu i
    · intro x hx' y hy hf
      have h' := (heq x hx' y hy d (dvd_refl _)).mpr (by rw [hf])
      exact h'.eq_of_lt_of_lt (Relabel.lt hx') (Relabel.lt hy)
    · intro z hzu
      obtain ⟨i,rfl⟩ := supplied hz' hzu
      exact ⟨a i,hits_live hp ha hv i,(hx i).symm⟩
  exact ⟨f,carry,recover_mass hp hlarge ha hc hz hz' hm carry hx,
    fun x h₁ y h₂ e hl => (heq x h₁ y h₂ e hl).mpr⟩

theorem lex_rigid (hd : 0 < d) (h : Lex P d u v) (k : Lex P d v u)
    (hp : Fresh P p) (hlarge : ∀ i, 4*mass d v+1 < p i)
    (ha : Optimal d p a v) (hh : spare d * total d p a v < size p)
    (hv : 0 < mass d v) (hm : mass d v = mass d u) :
    Equivalent d v u := by
  have h₂ : ∀ i, 1 < p i := fun i => (Nat.le_add_left _ _).trans_lt (hlarge i)
  obtain ⟨c,b,hc,he,hr⟩ := h.recover k hp h₂ ha (menu_valid hd (small hh))
  have hh' : spare d * total d p c u < size p := by rwa [he]
  obtain ⟨z,t,_,hhz,hz⟩ := k.recover h hp h₂ hc (menu_valid hd (small hh'))
  have hl := (card_le_card (mark_all hd h₂ hh' hm.symm hhz hz)).trans card_image_le
  have hx := not_empty (hv.trans_eq hm)
  obtain ⟨hi,hk⟩ := preserve hd h₂ hc hx hh hm he hr hl
  exact identifies hd h₂ hlarge ha hc (not_empty hv) hx hh hm he hi hk

end
end Frontier.Detection
