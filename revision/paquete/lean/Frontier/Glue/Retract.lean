import Frontier.Glue.Criteria

/-! Change a prescribed set of low digits and keep all the others.
This retraction onto a residue class respects every divisor of d. -/
namespace Frontier.Glue
open Finset
open scoped Classical
noncomputable section

variable {d e : ℕ}

theorem retract (hd : 0 < d) (he : e ∣ d) (a : ℕ) :
    ∃ P : ℕ → ℕ, (∀ x, P x < d) ∧ (∀ x, P x ≡ a [MOD e]) ∧
      (∀ x < d, x ≡ a [MOD e] → P x = x) ∧
      ∀ m, m ∣ d → ∀ x y, x ≡ y [MOD m] → P x ≡ P y [MOD m] := by
  choose z _ hz using pack_repr hd he
  refine ⟨fun x => pack d e a (z x),fun _ => Nat.mod_lt _ hd,
    fun _ => pack_left hd he _ _,?_,?_⟩
  · intro x hx ha
    have hh : pack d e a (z x) ≡ pack d e (x % e) (z x) [MOD d] := by
      apply (pack_iff hd he (dvd_refl _) _ _ _ _).mpr
      rw [Nat.gcd_eq_right he]
      exact ⟨ha.symm.trans (Nat.mod_modEq _ _).symm,Nat.ModEq.refl _⟩
    exact (hh.eq_of_lt_of_lt (Nat.mod_lt _ hd) (Nat.mod_lt _ hd)).trans
      ((hz x).trans (Nat.mod_eq_of_lt hx))
  · intro m hm x y hxy
    have hh : pack d e (x % e) (z x) ≡ pack d e (y % e) (z y) [MOD m] := by
      rw [hz,hz]
      exact ((Nat.mod_modEq _ _).of_dvd hm).trans (hxy.trans ((Nat.mod_modEq _ _).of_dvd hm).symm)
    exact (pack_iff hd he hm _ _ _ _).mpr
      ⟨Nat.ModEq.refl _,((pack_iff hd he hm _ _ _ _).mp hh).2⟩

theorem flip {x y m M : ℕ} (hM : 0 < M) (hm : m ∣ M) (h : x ≡ y [MOD m]) :
    opposite M x ≡ opposite M y [MOD m] := by
  apply Nat.ModEq.add_left_cancel' x
  exact ((cancels hM x).of_dvd hm).trans (((cancels hM y).of_dvd hm).symm.trans
    (h.symm.add_right _))

theorem sum_mod {V : Type*} {t : Finset V} {f g : V → ℕ} {m : ℕ}
    (h : ∀ i ∈ t, f i ≡ g i [MOD m]) :
    ∑ i ∈ t, f i ≡ ∑ i ∈ t, g i [MOD m] := by
  induction t using Finset.induction_on with
  | empty => simp only [sum_empty,Nat.ModEq.refl]
  | @insert j s hj ih =>
    rw [sum_insert hj,sum_insert hj]
    exact (h j (mem_insert_self _ _)).add (ih (fun _ hi => h _ (mem_insert_of_mem hi)))

end
end Frontier.Glue
