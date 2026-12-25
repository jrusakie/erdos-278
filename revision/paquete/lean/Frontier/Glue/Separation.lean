import Frontier.Glue.Budget

/-! No residues need be shared exactly when every interacting high pair
meets the full low period in the lcm of its original moduli. -/
namespace Frontier.Glue
open Finset
open scoped Classical
noncomputable section

variable {V : Type*}
variable {r n : V → ℕ} {t : Finset V} {d : ℕ} {U : ℕ → Finset V} {C : ℕ → V → ℕ}

def Separated (n : V → ℕ) (t : Finset V) (d : ℕ) :=
  ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ¬(rest n d i).Coprime (rest n d j) →
    d ∣ Nat.lcm (n i) (n j)

variable [DecidableEq V]

theorem no_lock : Separated n t d ↔ ∀ i ∈ t, lock n t d i ∣ 1 := by
  constructor
  · intro h i hi
    apply lock_dvd.mpr
    intro j hj hij hh
    by_cases hc : (rest n d i).Coprime (rest n d j)
    · rw [hc.gcd_eq_one]
    · exact (hh (h i hi j hj hij hc)).elim
  · intro h i hi j hj hij hc
    by_contra hh
    exact hc (Nat.eq_one_of_dvd_one (lock_dvd.mp (h i hi) j hj hij hh))

omit [DecidableEq V] in
theorem separated_iff (hn : ∀ i, 0 < n i) (hd : 0 < d) :
    Separated n t d ↔ ∀ b C, Coordinated (rest n d) d (slice n t d b) C := by
  rw [no_lock,← least_lock (w := fun _ => 1) hn hd]
  exact ⟨fun h b C => h C (fun _ _ => ⟨0,fun _ => Nat.modEq_one⟩) b,fun h C _ b => h b C⟩

omit [DecidableEq V] in
theorem independent (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n t)
    (h : Separated n t d) (b : V → ℕ) (C : ℕ → V → ℕ) :
    ∃ c, ∀ x < d, profile n t d (Cut.labels n t d b c) x =
      Cut.gap (rest n d) t (slice n t d b x) (C x) :=
  agree hn hd b ((board_iff (Cut.positive hn d) (fun _ _ => filter_subset _ _)).mp
    ((separated_iff hn (Nat.pos_of_dvd_of_pos hd (span_pos hn _))).mp h b C))

theorem conditioned (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n t)
    (b a : V → ℕ) (hc : ∀ x, ∀ i ∈ t, C x i ≡ a i [MOD lock n t d i]) :
    ∃ c, ∀ x < d, profile n t d (Cut.labels n t d b c) x =
      Cut.gap (rest n d) t (slice n t d b x) (C x) :=
  usable hn hd (fun i hi => constant_test hn (w := lock n t d) (dvd_refl _)
    ⟨a i,fun x => hc x i hi⟩) b

end
end Frontier.Glue
