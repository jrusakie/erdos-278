import Frontier.Six.Seats

/-! A concrete residue assignment with any prescribed lone pair
in a balanced parity class. No other private factors have to be read. -/
namespace Frontier.Six
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {m : ℕ} {n a b x y : I → ℕ}
variable {S T U V : Finset I} {i j u v : I} {B : Finset (Finset I)} {C : List (I → ℕ)}

def label (m : ℕ) (x : I → ℕ) (i j u : I) := x u % 2 + 2 * place (major m x) i j u

theorem label_fits (h : Shape m n) (x : I → ℕ) (i j : I) :
    Conflict.Fits n 2 x (label m x i j) := by
  apply (fits h).mpr
  intro u
  unfold label Nat.ModEq
  rw [Nat.add_mul_mod_self_left,Nat.mod_mod]

theorem label_lt (h : Shape m n) (hs : (major m x).card = m+1)
    (hi : i ∈ major m x) (hj : j ∈ major m x) (he : i ≠ j) (u : I) :
    label m x i j u < 2*m := by
  have := place_lt h hs hi hj he u
  have := Nat.mod_lt (x u) (by decide : 0 < 2)
  unfold label
  omega

theorem label_eq (hi : i ∈ major m x) (hj : j ∈ major m x) (he : i ≠ j) :
    label m x i j i = label m x i j j := by
  have hh : x i % 2 = x j % 2 := (same_side m x i j).mpr (iff_of_true hi hj)
  rw [label,label,hh,place,place,ite_eq_left hi,ite_eq_left hj,
    identify,identify,ite_eq_right he,ite_eq_left rfl]

theorem unique (h : Shape m n) (hs : (major m x).card = m+1)
    (hi : i ∈ major m x) (hj : j ∈ major m x) (he : i ≠ j) :
    Only n (label m x i j) i j := by
  intro u v huv hm
  rw [Meets,h.common u v huv] at hm
  have hh := hm.eq_of_lt_of_lt (label_lt h hs hi hj he u) (label_lt h hs hi hj he v)
  have hu := Nat.mod_lt (x u) (by decide : 0 < 2)
  have hv := Nat.mod_lt (x v) (by decide : 0 < 2)
  unfold label at hh
  have hs' : x u ≡ x v [MOD 2] := by unfold Nat.ModEq; omega
  exact place_inj hi he huv ((same_side m x u v).mp hs') (by omega)

theorem one (h : Shape m n) (hs : (major m x).card = m+1)
    (hi : i ∈ major m x) (hj : j ∈ major m x) (he : i ≠ j) :
    Conflict.Fits n 2 x (label m x i j) ∧ Only n (label m x i j) i j ∧
    Meets n (label m x i j) i j ∧ ∀ u, label m x i j u < n u := by
  refine ⟨label_fits h _ _ _,unique h hs hi hj he,?_,fun u =>
    (label_lt h hs hi hj he u).trans_le (Nat.le_of_dvd (h.pos _) (divides h _))⟩
  rw [Meets,label_eq hi hj he]

end
end Frontier.Six
