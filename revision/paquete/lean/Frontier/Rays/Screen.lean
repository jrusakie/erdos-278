import Frontier.Rays.Generate

/-! A deletion test with a number of steps independent of
cell magnitudes. Only multiplicities of responses are needed. -/
namespace Frontier.Rays
open Finset
open scoped Classical
noncomputable section
open Separation Menu
variable {d e p q D : ℕ} {u v z : Vector} {U W : Set Vector} {L R : Finset Vector}
open Tariff

def check (e : ℕ) (L : Finset Vector) (u : Vector) (j : Pattern e) (x : Bid e L → ℕ) : ℤ :=
  (↑(∑ i, x i*bank e L i j) : ℤ) - ↑((∑ i, x i)*column e u Prod.snd j)

def candidates (e : ℕ) (L : Finset Vector) (u : Vector) :=
  steps (check e L u) (univ : Finset (Pattern e)).toList (axes _)

def screen (e : ℕ) (L : Finset Vector) (u : Vector) :=
  ∃ x ∈ candidates e L u, 0 < ∑ i, x i

theorem check_form (e : ℕ) (L : Finset Vector) (u : Vector) (j : Pattern e) :
    Form (check e L u j) := by
  intro m n x y
  have hh : ∑ i, mix m n x y i * bank e L i j =
      m * (∑ i, x i * bank e L i j) + n * (∑ i, y i * bank e L i j) := by
    simp only [mix,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  have hk : ∑ i, mix m n x y i = m*(∑ i, x i) + n*(∑ i, y i) := by
    simp only [mix,sum_add_distrib,← mul_sum]
  rw [check,check,check,hh,hk]
  push_cast
  ring

theorem test (he : 0 < e) : screen e L u ↔ PriceLe e (↑L) u := by
  rw [Tariff.certificate he]
  constructor
  · rintro ⟨x,hx,h⟩
    refine ⟨x,h,?_⟩
    intro j
    have hh := obeys (check_form e L u) (univ : Finset (Pattern e)).toList hx j (by simp)
    rwa [check,sub_nonpos,Int.ofNat_le] at hh
  rintro ⟨r,hp,hh⟩
  have ht : Models r (candidates e L u) := by
    apply passes (check_form e L u) (origin r)
    intro j _
    rw [check,sub_nonpos,Int.ofNat_le]
    exact hh j
  have hk : Rate (fun x : Bid e L → ℕ => ∑ i, x i) := by
    intro m n x y
    simp only [mix,sum_add_distrib,← mul_sum]
  obtain ⟨x,hx,h₁,_⟩ := ratio (c:=1) ht hk hk hp (by simp)
  exact ⟨x,hx,h₁⟩

theorem count_checks (e : ℕ) (L : Finset Vector) (u : Vector) :
    (candidates e L u).card ≤ cap (catalogue e).card (L.card * (paints e).card) := by
  have h : (axes (Bid e L)).card ≤ Fintype.card (Bid e L) :=
    card_image_le.trans (card_univ.le)
  have he := bound (check e L u) (univ : Finset (Pattern e)).toList h
  simpa only [candidates,Bid,Pattern,length_toList,card_univ,Fintype.card_prod,
    Fintype.card_coe] using he

end
end Frontier.Rays
