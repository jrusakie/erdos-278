import Frontier.Capacity

/-! The two period-72 counterexamples. A common structural obstruction
in the smaller period 24. No enumeration of residue assignments. -/
namespace Frontier.Parity
open Finset Points

def binary (a : ℕ → ℕ) := remove (remove (range 8) 4 (a 4)) 8 (a 8)
def twoRows (V : Cells) (c : ℕ) := remove (expand V 8 24) 3 c
def early (a : ℕ → ℕ) :=
  remove (remove (twoRows (binary a) (a 3)) 6 (a 6)) 12 (a 12)

def finalA (a : ℕ → ℕ) := remove (expand (early a) 24 72) 18 (a 18)
def finalB (a : ℕ → ℕ) :=
  remove (remove (remove (remove (expand (remove (early a) 24 (a 24)) 24 72)
    9 (a 9)) 18 (a 18)) 36 (a 36)) 72 (a 72)

theorem binary_size (a : ℕ → ℕ) :
    binary a ⊆ range 8 ∧ 5 ≤ (binary a).card := by
  let V := remove (range 8) 4 (a 4)
  have he : (range 8).card = 8 := card_range _
  have hs : V ⊆ range 8 := sub_remove _ _ _
  have h₄ : (fibre (range 8) 4 (a 4)).card ≤ 2 :=
    capacity (Subset.refl _) (by decide) (by decide) _
  have h₈ : (fibre V 8 (a 8)).card ≤ 1 := capacity hs (by decide) (by decide) _
  have hc : (fibre (range 8) 4 (a 4)).card + V.card = (range 8).card := accounting _ _ _
  have hh : (fibre V 8 (a 8)).card + (binary a).card = V.card := accounting _ _ _
  exact ⟨Subset.trans (sub_remove _ _ _) hs,by omega⟩

theorem twoRows_size {V : Cells} (hv : V ⊆ range 8) (c : ℕ) :
    (twoRows V c).card = 2 * V.card := by
  have he : (expand V 8 24).card = 3*V.card := expand_card hv (by decide)
  have hg : (fibre (expand V 8 24) 3 c).card = (fibre V 1 c).card :=
    intercept hv (by decide) (by decide) (by decide) _
  have h₁ : fibre V 1 c = V := by ext x; simp [fibre,Nat.mod_one]
  rw [h₁] at hg
  have := accounting (expand V 8 24) 3 c
  unfold twoRows
  omega

theorem parity_size {V : Cells} (hv : V ⊆ range 8) (c b : ℕ) :
    (fibre (twoRows V c) 2 b).card = 2 * (fibre V 2 b).card := by
  rw [twoRows,fibre_remove,fibre_expand (by decide : 2 ∣ 8)]
  exact twoRows_size (Subset.trans (sub_fibre _ _ _) hv) c

theorem twoRows_le {V : Cells} (hv : V ⊆ range 8) (c b : ℕ) :
    (fibre (twoRows V c) 6 b).card ≤ (fibre V 2 b).card :=
  (fibre_mono (sub_remove _ 3 c) _ _).trans_eq
    (intercept hv (by decide) (by decide) (by decide : 24 = Nat.lcm 8 6) b)

theorem early_range (a : ℕ → ℕ) : early a ⊆ range 24 :=
  Subset.trans (sub_remove _ _ _) (Subset.trans (sub_remove _ _ _)
    (Subset.trans (sub_remove _ _ _) (inside _ _ _)))

/-- Four surviving points force full use of the 6- and 12-rows.
They have the same parity. Any hypothetical three in a single 6-fibre
would have that parity as well, exceeding its capacity of eight. -/
theorem four (a : ℕ → ℕ) :
    4 ≤ (early a).card ∧
    ((early a).card = 4 → ∀ b, (fibre (early a) 6 b).card ≤ 2) := by
  let V := binary a
  let G := twoRows V (a 3)
  let W := remove G 6 (a 6)
  let U := early a
  have ⟨hv,h₅⟩ : V ⊆ range 8 ∧ 5 ≤ V.card := binary_size a
  change 5 ≤ V.card at h₅
  have hg : G ⊆ range 24 := Subset.trans (sub_remove _ _ _) (inside _ _ _)
  have hw : W ⊆ G := sub_remove _ _ _
  have hu : U ⊆ W := sub_remove _ _ _
  have h₀ : G.card = 2*V.card := twoRows_size hv _
  have h₆ : (fibre G 6 (a 6)).card + W.card = G.card := accounting _ _ _
  have h₁₂ : (fibre W 12 (a 12)).card + U.card = W.card := accounting _ _ _
  have h₄ : (fibre G 6 (a 6)).card ≤ 4 := capacity hg (by decide) (by decide) _
  have h₂ : (fibre W 12 (a 12)).card ≤ 2 :=
    capacity (Subset.trans hw hg) (by decide) (by decide) _
  change 4 ≤ U.card ∧ (U.card = 4 → ∀ b, (fibre U 6 b).card ≤ 2)
  refine ⟨by omega,?_⟩
  intro he b
  have hf : (fibre G 6 (a 6)).card ≤ (fibre V 2 (a 6)).card := twoRows_le hv _ _
  have same (z : ℕ) (hz : 2 ≤ (fibre V 2 z).card) : z % 2 = a 6 % 2 := by
    by_contra hne
    have := disjoint_cost hne V
    omega
  have hl : (fibre W 12 (a 12)).card ≤ (fibre V 2 (a 12)).card :=
    (finer (by decide : 6 ∣ 12) _ _).trans
      ((fibre_mono hw _ _).trans (twoRows_le hv _ _))
  have hs := same (a 12) (by omega)
  by_contra! h
  have hb : (fibre U 6 b).card ≤ (fibre V 2 b).card :=
    (fibre_mono (Subset.trans hu hw) _ _).trans (twoRows_le hv _ _)
  have ht := same b (by omega)
  have hd := debit (by decide : 2 ∣ 6) ht G
  have hd' : (fibre W 12 (a 12)).card + (fibre U 2 b).card = (fibre W 2 b).card :=
    debit (by decide : 2 ∣ 12) (ht.trans hs.symm) W
  have h₈ : (fibre G 2 b).card = 2*(fibre V 2 b).card := parity_size hv _ _
  have hcap : (fibre V 2 b).card ≤ 4 := capacity hv (by decide) (by decide) _
  have hh := finer (by decide : 2 ∣ 6) U b
  change (fibre G 6 (a 6)).card + (fibre W 2 b).card = (fibre G 2 b).card at hd
  omega

theorem at_least_ten (a : ℕ → ℕ) : 10 ≤ (finalA a).card := by
  have ⟨h,h'⟩ := four a
  have he : (expand (early a) 24 72).card = 3*(early a).card :=
    expand_card (early_range a) (by decide)
  have hi : (fibre (expand (early a) 24 72) 18 (a 18)).card = (fibre (early a) 6 (a 18)).card :=
    intercept (early_range a) (by decide) (by decide) (by decide) _
  have hr := accounting (expand (early a) 24 72) 18 (a 18)
  have hc := fibre_le (early a) 6 (a 18)
  unfold finalA
  by_cases ha : (early a).card = 4
  · have := h' ha (a 18)
    omega
  · omega

theorem at_least_one (a : ℕ → ℕ) : 1 ≤ (finalB a).card := by
  have ⟨h,h'⟩ := four a
  let U := remove (early a) 24 (a 24)
  let W := expand U 24 72
  let Y := remove W 9 (a 9)
  let Z := remove Y 18 (a 18)
  let T := remove Z 36 (a 36)
  have hu : U ⊆ early a := sub_remove _ _ _
  have hs := Subset.trans hu (early_range a)
  have hy : Y ⊆ W := sub_remove _ _ _
  have hz : Z ⊆ W := Subset.trans (sub_remove _ _ _) hy
  have ht : T ⊆ W := Subset.trans (sub_remove _ _ _) hz
  have h₀ : (fibre (early a) 24 (a 24)).card + U.card = (early a).card := accounting _ _ _
  have h₁ : (fibre (early a) 24 (a 24)).card ≤ 1 :=
    capacity (early_range a) (by decide) (by decide) _
  have he : W.card = 3*U.card := expand_card hs (by decide)
  have h₉ : (fibre W 9 (a 9)).card ≤ U.card :=
    (intercept hs (by decide) (by decide) (by decide : 72 = Nat.lcm 24 9) _).le.trans
      (fibre_le _ _ _)
  have h₁₈ : (fibre Y 18 (a 18)).card ≤ (fibre U 6 (a 18)).card :=
    (fibre_mono hy _ _).trans_eq (intercept hs (by decide) (by decide) (by decide) _)
  have h₃₆ : (fibre Z 36 (a 36)).card ≤ 2 :=
    capacity (Subset.trans hz (inside U 24 72)) (by decide) (by decide) _
  have h₇₂ : (fibre T 72 (a 72)).card ≤ 1 :=
    capacity (Subset.trans ht (inside U 24 72)) (by decide) (by decide) _
  have hY : (fibre W 9 (a 9)).card + Y.card = W.card := accounting _ _ _
  have hZ : (fibre Y 18 (a 18)).card + Z.card = Y.card := accounting _ _ _
  have hT : (fibre Z 36 (a 36)).card + T.card = Z.card := accounting _ _ _
  have hF : (fibre T 72 (a 72)).card + (finalB a).card = T.card := accounting _ _ _
  have hc := fibre_le U 6 (a 18)
  by_cases h3 : U.card = 3
  · have hh := (fibre_mono hu 6 (a 18)).trans (h' (by omega) (a 18))
    omega
  · omega

end Frontier.Parity
