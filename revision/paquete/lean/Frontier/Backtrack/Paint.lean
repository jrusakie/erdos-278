import Frontier.Backtrack.Adjust
import Frontier.Finite
namespace Frontier.Backtrack
open Finset
open scoped Classical
noncomputable section
variable {p q d e : ℕ} {u v z f : Vector} {I : Type*} {n a b : I → ℕ} {s t : Finset I}

def change (n : I → ℕ) (q e : ℕ) (b : I → ℕ) (φ : Ink) :=
  fun i => adjust q e (b i) (φ (tag n e b i))

theorem colors (φ : Ink) (e : ℕ) : ∃ ψ ∈ paints e,
    ∀ j ∈ alphabet e, ψ j ≡ φ j [MOD j.1] := by
  let f : ↥(alphabet e) → ℕ := fun t => φ t.val % t.val.1
  let ψ : Ink := fun j => if hj : j ∈ alphabet e then f ⟨j,hj⟩ else 0
  refine ⟨ψ,mem_image.mpr ⟨f,Fintype.mem_piFinset.mpr ?_,rfl⟩,?_⟩
  · intro j
    have h := (mem_filter.mp j.property).2.2
    exact mem_range.mpr (Nat.mod_lt _ (Nat.zero_le _ |>.trans_lt h))
  intro j hj
  rw [show ψ j = f ⟨j,hj⟩ from dite_eq_left hj]
  exact Nat.mod_modEq _ _

theorem finite_change (hq : 0 < q) (he : e ∣ q)
    (ht : ∀ i ∈ t, n i ∣ q) {b' : I → ℕ} (hm : Moved n t q e b b') (d : ℕ) :
    ∃ φ ∈ paints e, profile n t d (change n q e b φ) = profile n t d b' := by
  obtain ⟨c,ψ,hc⟩ := hm
  obtain ⟨φ,hφ,hp⟩ := colors ψ e
  have he' := Nat.pos_of_dvd_of_pos he hq
  refine ⟨φ,hφ,same (fun i hi => ?_) d⟩
  obtain ⟨_,hk,hb⟩ := hc i hi
  rw [change,adjust_pack hq he hk,hb,repaint]
  refine (pack_iff hq he (ht i hi) _ _ _ _).mpr ⟨hp _ ?_,Nat.ModEq.rfl⟩
  have hs := Nat.gcd_dvd_right (n i) e
  have hl := Nat.le_of_dvd he' hs
  have ha := Nat.mod_lt (b i) (Nat.gcd_pos_of_pos_right (n i) he')
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range_succ_iff.mpr hl,
    mem_range.mpr (ha.trans_le hl)⟩,hs,ha⟩

end
end Frontier.Backtrack
