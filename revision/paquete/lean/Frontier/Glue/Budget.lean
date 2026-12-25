import Frontier.Glue.Independent

/-! The exact minimum amount of one high label which must be shared
across cells in a uniform independent selection by residues. -/
namespace Frontier.Glue
open Finset
open scoped Classical
noncomputable section

variable {V : Type*}
variable {r n : V → ℕ} {t : Finset V} {d : ℕ} {U : ℕ → Finset V} {C : ℕ → V → ℕ}
variable [DecidableEq V] {i : V} {w : V → ℕ}

def lock (n : V → ℕ) (t : Finset V) (d : ℕ) (i : V) :=
  (t.filter (fun j => i ≠ j ∧ ¬ d ∣ Nat.lcm (n i) (n j))).lcm
    (fun j => Nat.gcd (rest n d i) (rest n d j))

def Same (w : V → ℕ) (i : V) (F : ℕ → ℕ) :=
  ∃ a : ℕ, ∀ x, F x ≡ a [MOD w i]

theorem lock_dvd {m : ℕ} :
    lock n t d i ∣ m ↔ ∀ j ∈ t, i ≠ j → ¬ d ∣ Nat.lcm (n i) (n j) →
      Nat.gcd (rest n d i) (rest n d j) ∣ m := by
  constructor
  · intro h j hj hu hv
    exact (dvd_lcm (mem_filter.mpr ⟨hj,hu,hv⟩)).trans h
  · intro h
    apply Finset.lcm_dvd
    intro j hj
    obtain ⟨hj,hu,hv⟩ := mem_filter.mp hj
    exact h j hj hu hv

theorem lock_high (n : V → ℕ) (t : Finset V) (d : ℕ) (i : V) :
    lock n t d i ∣ rest n d i :=
  lock_dvd.mpr fun _ _ _ _ => Nat.gcd_dvd_left _ _

theorem constant_test (hn : ∀ i, 0 < n i) (h : lock n t d i ∣ w i)
    {F : ℕ → ℕ} (hf : Same w i F) : RowTest n t d i F := by
  intro j hj hij x hx y hy hu hv
  by_cases hh : d ∣ Nat.lcm (n i) (n j)
  · have he := ((Nat.mod_lcm hu hv).of_dvd (recover_dvd (hn i) (hn j) hh)).eq_of_lt_of_lt hx hy
    rw [he]
  · obtain ⟨a,ha⟩ := hf
    exact ((ha x).trans (ha y).symm).of_dvd (lock_dvd.mp h j hj hij hh)

theorem lock_necessary (hn : ∀ i, 0 < n i) (hd : 0 < d)
    (h : ∀ F, Same w i F → RowTest n t d i F) : lock n t d i ∣ w i := by
  apply lock_dvd.mpr
  intro j hj hij hh
  let u := (n i).gcd d
  let v := (n j).gcd d
  let x := u.lcm v
  have hp : 0 < x := Nat.lcm_pos (Nat.gcd_pos_of_pos_left _ (hn i)) (Nat.gcd_pos_of_pos_left _ (hn j))
  have hl : x ∣ d := Nat.lcm_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have he : x ∣ Nat.lcm (n i) (n j) := Nat.lcm_dvd
    ((Nat.gcd_dvd_left _ _).trans (Nat.dvd_lcm_left _ _))
    ((Nat.gcd_dvd_left _ _).trans (Nat.dvd_lcm_right _ _))
  have hx : x < d := lt_of_le_of_ne (Nat.le_of_dvd hd hl) (fun h => hh (h ▸ he))
  let F : ℕ → ℕ := fun y => if y = 0 then 0 else w i
  have hf : Same w i F := by
    refine ⟨0,fun y => ?_⟩
    unfold F
    split
    · exact Nat.ModEq.refl _
    · exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have hxy := h F hf j hj hij x hx 0 hd
    (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_lcm_left u v))
    (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_lcm_right u v))
  simpa only [F,ite_eq_right hp.ne',ite_eq_left rfl,Nat.modEq_zero_iff_dvd] using hxy

theorem least_lock (hn : ∀ i, 0 < n i) (hd : 0 < d) :
    Safe n t d (Same w) ↔ ∀ i ∈ t, lock n t d i ∣ w i := by
  rw [safe_iff hn hd (M := Same w) (fun _ _ => ⟨0,fun _ => Nat.ModEq.refl _⟩)]
  exact ⟨fun h i hi => lock_necessary hn hd (h i hi),fun h i hi _ => constant_test hn (h i hi)⟩

end
end Frontier.Glue
