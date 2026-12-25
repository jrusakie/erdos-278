import Frontier.Compact.Constraints

/-! Difference constraints with varying moduli. A label c on x → y
requires f x + c ≡ f y. A walk has the gcd of its edge moduli. -/
namespace Frontier.Glue
open Finset
open scoped Classical
noncomputable section

variable {V : Type*}

abbrev Edges (V : Type*) := V → V → ℕ → ℕ → Prop
def opposite (m c : ℕ) := m - c % m

inductive Walk (E : Edges V) : V → V → ℕ → ℕ → Prop where
  | edge {x y m c} : E x y m c → Walk E x y m c
  | back {x y m c} : Walk E x y m c → Walk E y x m (opposite m c)
  | join {x y z m c r b} : Walk E x y m c → Walk E y z r b → Walk E x z (m.gcd r) (c+b)

def Bounds (E : Edges V) (M : ℕ) := ∀ x y m c, E x y m c → 0 < m ∧ m ≤ M

def Balanced (E : Edges V) := ∀ x m c, Walk E x x m c → m ∣ c

def Fits (E : Edges V) (f : V → ℕ) := ∀ x y m c, E x y m c → f x + c ≡ f y [MOD m]

def PartialFit (E : Edges V) (s : Finset V) (f : V → ℕ) :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ m c, Walk E x y m c → f x + c ≡ f y [MOD m]

variable {E : Edges V} {x y : V} {M m c a b : ℕ}

theorem walk_bounds (h : Bounds E M) (w : Walk E x y m c) : 0 < m ∧ m ≤ M := by
  induction w with
  | edge he => exact h _ _ _ _ he
  | back _ ih => exact ih
  | join _ _ ih _ => exact ⟨Nat.gcd_pos_of_pos_left _ ih.1,(Nat.gcd_le_left _ ih.1).trans ih.2⟩

theorem cancels (hm : 0 < m) (c : ℕ) : c + opposite m c ≡ 0 [MOD m] := by
  have hc : c % m + opposite m c = m := Nat.add_sub_of_le (Nat.mod_lt _ hm).le
  exact ((Nat.mod_modEq c m).symm.add_right _).trans (hc.symm ▸
    (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))

theorem backwards (hm : 0 < m) (h : a+c ≡ b [MOD m]) :
    b+opposite m c ≡ a [MOD m] := by
  apply (h.symm.add_right _).trans
  rw [Nat.add_assoc]
  simpa only [add_zero] using (cancels hm c).add_left a

theorem forwards (hm : 0 < m) (h : b+opposite m c ≡ a [MOD m]) : a+c ≡ b [MOD m] := by
  apply (h.symm.add_right _).trans
  rw [Nat.add_assoc,Nat.add_comm (opposite _ _) c]
  simpa only [add_zero] using (cancels hm c).add_left b

theorem follow (h : Bounds E M) {f : V → ℕ} (hf : Fits E f)
    (w : Walk E x y m c) : f x + c ≡ f y [MOD m] := by
  induction w with
  | edge he => exact hf _ _ _ _ he
  | back w ih => exact backwards (walk_bounds h w).1 ih
  | join _ _ hl hr =>
    rw [← Nat.add_assoc]
    exact ((hl.of_dvd (Nat.gcd_dvd_left _ _)).add_right _).trans (hr.of_dvd (Nat.gcd_dvd_right _ _))

theorem necessary (h : Bounds E M) {f : V → ℕ} (hf : Fits E f) : Balanced E := by
  intro x m c hw
  have he := follow h hf hw
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.add_left_cancel' (f x)
  rwa [Nat.add_zero]

end
end Frontier.Glue
