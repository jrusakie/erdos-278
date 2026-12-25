import Frontier.Alternative.Mixture

/-! No optimization oracle is required to pass from the arithmetic
price test to real mixtures or real linear prices. -/
namespace Frontier.Tariff
open Finset Separation Menu
open scoped Classical
noncomputable section
open _root_.Frontier.Alternative
variable {d k p q : ℕ} {u v z : Vector} {L R : Finset Vector}

abbrev Bid (d : ℕ) (L : Finset Vector) := ↥L × ↥(paints d)
def bank (d : ℕ) (L : Finset Vector) (i : Bid d L) := column d i.1.val i.2.val

theorem certificate (hd : 0 < d) :
    PriceLe d (↑L) u ↔ ∃ r, Mix (bank d L) (column d u Prod.snd) r := by
  rw [weighted hd,← iff_mix]
  constructor
  · intro h w
    obtain ⟨x,hx,φ,hφ⟩ := h w
    obtain ⟨ψ,hψ,h⟩ := paint_normal φ d
    exact ⟨(⟨x,hx⟩,⟨ψ,hψ⟩),show dot w (column d x ψ) ≤ _ by rw [h];exact hφ⟩
  intro h w
  obtain ⟨⟨x,φ⟩,hi⟩ := h w
  exact ⟨_,x.property,_,hi⟩

def feasible (d : ℕ) (L : Finset Vector) (y : ℕ → ℝ) (a : Bid d L → ℝ) :=
  (∀ x < d, 0 ≤ y x) ∧ (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧
  ∀ t : Pattern d, (∑ i, a i*bank d L i t) ≤
    ∑ x ∈ range d, if Miss t.val Prod.snd x then y x else 0

def normalize {J : Type*} [Fintype J] (r : J → ℕ) (i : J) : ℝ :=
  (r i : ℝ) / ↑(∑ k, r k)

theorem gather {J : Type*} [Fintype J] (f : J → ℝ) (x : ℝ) :
    (∑ i, f i / x) = (∑ i, f i) / x := by simp only [div_eq_mul_inv,sum_mul]

theorem rational {r : Bid d L → ℕ} (hm : Mix (bank d L) (column d u Prod.snd) r) :
    feasible d L (fun x => u x) (normalize r) := by
  have he : (0:ℝ) < ↑(∑ i, r i) := by exact_mod_cast hm.1
  refine ⟨fun _ _ => Nat.cast_nonneg _,fun _ => div_nonneg (Nat.cast_nonneg _) he.le,?_,?_⟩
  · unfold normalize
    rw [gather,← Nat.cast_sum,div_self he.ne']
  intro t
  simp only [normalize,div_mul_eq_mul_div,gather]
  rw [div_le_iff₀ he,mul_comm _ (↑(∑ i, r i) : ℝ)]
  have he' : (∑ i, (r i : ℝ)*bank d L i t) ≤
      (↑(∑ i, r i) : ℝ)*(column d u Prod.snd t) := by exact_mod_cast hm.2 t
  simpa only [column,response,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero] using he'

theorem prices (hd : 0 < d) (hu : PriceLe d (↑L) u)
    (w : Pattern d → ℝ) (hw : ∀ t, 0 ≤ w t) :
    ∃ i, price w (bank d L i) ≤ price w (column d u Prod.snd) := by
  obtain ⟨_,hm⟩ := (certificate hd).mp hu
  exact Alternative.witness hm w hw

end
end Frontier.Tariff
