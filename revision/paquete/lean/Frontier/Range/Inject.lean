import Frontier.Abundant.Count

/-! Restricted injections retain minimality. Only differences of
short fibre counts on the retained words have to survive reduction. -/
namespace Frontier.Range
open Finset Abundant Anchor Orbit
open scoped Classical
noncomputable section

variable {I : Type*} {n a x y : I → ℕ} {s H : Finset I} {d : ℕ} {i : I} {D W : Finset ℕ}

theorem hear (hp : Private n s d) (h : Shape n s d D H) (ha : Full n (s \ H) d D a)
    (hi : i ∈ H) (hx : Injection s H d a x) (hy : Injection s H d a y)
    (he : (clear n s x).card = (clear n s y).card) :
    profile n (s \ H) d a (x i) ≡ profile n (s \ H) d a (y i) [MOD rest n d i] := by
  have ht := h.subset hi
  have hc : Nat.Coprime (rest n d i) (factor (rest n d) H i) := by
    refine Nat.Coprime.mul_right ((Nat.coprime_self_sub_right (hp.large i ht).le).mpr
      (Nat.coprime_one_right _)) (Nat.Coprime.prod_right fun j hj => ?_)
    exact hp.sep i ht j (h.subset (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm
  have hh := Abundant.isolate hp h ha hx hi
  rw [he] at hh
  exact Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one (hh.symm.trans (Abundant.isolate hp h ha hy hi))

def narrow (hw : W ⊆ range d) (f : ↥H ↪ ↥W) : ↥H ↪ Fin d :=
  ⟨fun i => ⟨(f i).val,mem_range.mp (hw (f i).property)⟩,
    fun _ _ he => f.injective (Subtype.ext (congrArg Fin.val he))⟩

theorem many (hp : Private n s d) (h : Shape n s d D H) (ha : Full n (s \ H) d D a)
    (hw : W ⊆ range d)
    (hf : ∀ i ∈ H, ∀ u ∈ W, ∀ v ∈ W,
      profile n (s \ H) d a u ≡ profile n (s \ H) d a v [MOD rest n d i] → u=v) :
    W.card.descFactorial H.card ≤ (values n s).card := by
  have hh (f : ↥H ↪ ↥W) : (clear n s (fill a H (narrow hw f))).card ∈ values n s := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),
      _,(antichain hp h ha (narrow hw f)).1,rfl⟩
    exact (card_le_card (filter_subset _ _)).trans_eq (card_range _)
  let F := fun f : ↥H ↪ ↥W => (⟨_,hh f⟩ : ↥(values n s))
  have hi : Function.Injective F := by
    intro f g he
    have hc : (clear n s (fill a H (narrow hw f))).card =
        (clear n s (fill a H (narrow hw g))).card := congrArg Subtype.val he
    ext i
    have hm := hear hp h ha i.property (words s a (narrow hw f)) (words s a (narrow hw g)) hc
    rw [word,word] at hm
    exact hf _ i.property _ (f i).property _ (g i).property hm
  simpa only [Fintype.card_embedding_eq,Fintype.card_coe] using
    Fintype.card_le_of_injective F hi

end
end Frontier.Range
