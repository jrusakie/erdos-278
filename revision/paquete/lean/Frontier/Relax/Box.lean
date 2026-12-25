import Frontier.Relax.Fibre

/-! A bounded numerical domain independent of the internal rows.
The price predicate in this construction is the finite one. -/
namespace Frontier.Relax
open Finset Relabel Menu Orbit
open scoped Classical
noncomputable section
variable {I : Type*} {n : I → ℕ} {s t : Finset I} {d p q : ℕ}
variable {u v z : Vector} {U W A : Set Vector} {S : Finset Vector}

def box (p d : ℕ) : Finset Vector :=
  (Fintype.piFinset (fun _ : Fin d => range (p/d+1))).image
    (fun f i => if h : i < d then f ⟨i,h⟩ else 0)

theorem mem_box : u ∈ box p d ↔ Trim d u ∧ ∀ x < d, u x ≤ p/d := by
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    exact ⟨fun i hi => dite_eq_right hi,fun i hi => by
      simp only [dite_eq_left hi]
      exact Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hf ⟨i,hi⟩))⟩
  rintro ⟨h,h'⟩
  exact mem_image.mpr ⟨fun i => u i.val,Fintype.mem_piFinset.mpr
    (fun i => mem_range.mpr (Nat.lt_succ_of_le (h' _ i.isLt))),
    funext fun i => by split <;> [rfl;exact (h i (by assumption)).symm]⟩

theorem box_mass (h : u ∈ box p d) : mass d u ≤ p := by
  apply le_trans (b := ∑ _ ∈ range d, p/d) (sum_le_sum
    (fun i hi => (mem_box.mp h).2 i (mem_range.mp hi)))
  rw [sum_const,card_range,smul_eq_mul]
  exact Nat.mul_div_le _ _

theorem member (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n s) (a : I → ℕ) :
    profile n s d a ∈ box (spanOf n s) d := by
  refine mem_box.mpr ⟨real_trim hn hd a, fun i hi => ?_⟩
  rw [← constant_project hd hi]
  unfold profile project
  apply sum_le_sum
  intro x _
  split
  · unfold free
    split <;> simp
  exact le_rfl

def relax (p d : ℕ) (U : Set Vector) : Finset Vector :=
  (box p d).filter (FiniteTest d p U)

theorem rule (hd : 0 < d) (hu : U ⊆ ↑(box p d)) :
    u ∈ relax p d U ↔ u ∈ box p d ∧ PriceLe d U u := by
  rw [relax,mem_filter]
  exact and_congr_right (fun h => (finite_prices hd (fun _ hz => box_mass (hu hz)) (box_mass h)).symm)

theorem boxed (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n s)
    (hu : U ⊆ universeOf n s d) : U ⊆ ↑(box (spanOf n s) d) := by
  intro u h
  obtain ⟨a,rfl⟩ := hu h
  exact member hn hd a

theorem present (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n s)
    (hu : U ⊆ universeOf n s d) (hg : Generates d U (universeOf n s d)) (a : I → ℕ) :
    profile n s d a ∈ relax (spanOf n s) d U :=
  (rule (Nat.pos_of_dvd_of_pos hd (span_pos hn s)) (boxed hn hd hu)).mpr
    ⟨member hn hd a,hg _ ⟨a,rfl⟩⟩

end
end Frontier.Relax
