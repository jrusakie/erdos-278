import Frontier.Rays.Data

/-! A finite generator for every left menu. The list order may be
changed, with no change in the conclusions. -/
namespace Frontier.Rays
open Finset
open scoped Classical
noncomputable section
open Separation Menu
variable {d e p q D : ℕ} {u v z : Vector} {U W : Set Vector} {L R : Finset Vector}
open Tariff
variable {x : Ray e L}

def pool (e : ℕ) (L : Finset Vector) : Finset (Ray e L) :=
  steps demand (univ : Finset (Pattern e)).toList (axes _)

def positive (e : ℕ) (L : Finset Vector) :=
  (pool e L).filter (fun x => 0 < height x)

def budget (e n : ℕ) := cap (catalogue e).card (n * (paints e).card + e)

theorem number (e : ℕ) (L : Finset Vector) : (positive e L).card ≤ budget e L.card := by
  have ha : (axes (Index e L)).card ≤ Fintype.card (Index e L) :=
    card_image_le.trans (card_univ.le)
  have he := bound (demand (L:=L)) (univ : Finset (Pattern e)).toList ha
  apply (card_filter_le _ _).trans
  simpa only [pool,budget,Index,Bid,Pattern,length_toList,card_univ,Fintype.card_sum,
    Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] using he

theorem legal (hx : x ∈ positive e L) : 0 < height x ∧
    ∀ j, sumCost j x ≤ column e (cells x) Prod.snd j := by
  obtain ⟨hp,hh⟩ := mem_filter.mp hx
  refine ⟨hh,fun j => ?_⟩
  have hm := obeys demands (univ : Finset (Pattern e)).toList hp j (by simp)
  rwa [demand,sub_nonpos,Int.ofNat_le] at hm

theorem scale_rate {F : Vector → ℕ} (hF : Rate F) (m : ℕ) (u : Vector) :
    F (scale m u) = m * F u := hz hF m u

theorem no_worse (he : 0 < e) (hu : Relax.Trim e u) (hp : PriceLe e (↑L) u)
    {F : Vector → ℕ} (hF : Rate F) :
    ∃ x ∈ positive e L, F (cells x) ≤ F u * height x := by
  obtain ⟨r,hr⟩ := (Tariff.certificate he).mp hp
  have hm : Models (fill r u) (pool e L) :=
    passes demands (origin _) _ (fun j _ => satisfied hu hr j)
  have hf : F (cells (fill r u)) ≤ F u * height (fill r u) := by
    rw [filled r hu,scale_rate hF,Nat.mul_comm]
    exact le_rfl
  obtain ⟨x,hx,ht,hc⟩ := ratio hm (cells_linear hF e L) (height_linear e L)
    (show 0 < height (fill r u) from hr.1) hf
  exact ⟨x,mem_filter.mpr ⟨hx,ht⟩,hc⟩

theorem backed (he : 0 < e) (hx : x ∈ positive e L) :
    PriceLe e (scale (height x) '' ↑L) (cells x) := by
  obtain ⟨hp,hq⟩ := legal hx
  let M := fun i : Bid e L => column e (scale (height x) i.1.val) i.2.val
  have hm : Alternative.Mix M (column e (cells x) Prod.snd) (fun i => x (.inl i)) := by
    refine ⟨hp,fun j => le_trans ?_ (Nat.mul_le_mul_left (height x) (hq j))⟩
    unfold sumCost
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hi : M i j = height x * bank e L i j := hz (cost e i.2.val j.val) _ i.1.val
    rw [hi,mul_left_comm]
  apply (weighted he).mpr
  intro w
  obtain ⟨i,hi⟩ := Alternative.iff_mix.mpr ⟨_,hm⟩ w
  exact ⟨_,⟨_,i.1.property,rfl⟩,_,hi⟩

end
end Frontier.Rays
