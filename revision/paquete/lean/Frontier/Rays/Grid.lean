import Frontier.Rays.Generate
namespace Frontier.Rays
open Finset
open scoped Classical
noncomputable section
open Separation Menu
variable {d e p q D : ℕ} {u v z : Vector} {U W : Set Vector} {L R : Finset Vector}
open Tariff
variable {x : Ray e L}

def denom (e : ℕ) (L : Finset Vector) := ∏ x ∈ positive e L, height x

def normalize (x : Ray e L) := scale (denom e L / height x) (cells x)

def grid (e : ℕ) (L : Finset Vector) := (positive e L).image normalize

theorem denom_pos (e : ℕ) (L : Finset Vector) : 0 < denom e L :=
  prod_pos fun _ hx => (legal hx).1

theorem factor (hx : x ∈ positive e L) : denom e L / height x * height x = denom e L :=
  Nat.div_mul_cancel (dvd_prod_of_mem _ hx)

theorem enlarge (D : ℕ) (h : PriceLe d U u) :
    PriceLe d (scale D '' U) (scale D u) := by
  intro m T hT
  obtain ⟨v,hv,φ,hh⟩ := h m T hT
  refine ⟨_,⟨_,hv,rfl⟩,φ,?_⟩
  rw [scale_price,scale_price]
  exact Nat.mul_le_mul_left _ hh

theorem point (he : 0 < e) (hu : u ∈ grid e L) :
    Relax.Trim e u ∧ PriceLe e (scale (denom e L) '' ↑L) u := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  refine ⟨fun i hi => by rw [normalize,scale,trimmed x i hi,Nat.mul_zero],?_⟩
  have hh := enlarge (denom e L / height x) (backed he hx)
  rw [Set.image_image] at hh
  simp only [product,factor hx] at hh
  exact hh

theorem substituting (he : 0 < e) (hu : Relax.Trim e u) (hp : PriceLe e (↑L) u)
    {F : Vector → ℕ} (hF : Rate F) :
    ∃ z ∈ grid e L, F z ≤ denom e L * F u := by
  obtain ⟨x,hx,h⟩ := no_worse he hu hp hF
  refine ⟨_,mem_image_of_mem normalize hx,?_⟩
  rw [normalize,scale_rate hF]
  refine (Nat.mul_le_mul_left _ h).trans_eq ?_
  rw [Nat.mul_comm (F u),← Nat.mul_assoc,factor hx]

end
end Frontier.Rays
