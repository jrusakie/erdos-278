import Frontier.Orbit.Capacity

/-! On two rows the formula for a minimum menu is exactly the number
of divisors of the shared low modulus. -/
namespace Frontier.Orbit
open Finset Relabel Menu
open scoped Classical
noncomputable section

def label (m x y : ℕ) := m.gcd (x-y+(y-x))

theorem divides_label {x y m e : ℕ} (h : e ∣ m) : e ∣ label m x y ↔ x ≡ y [MOD e] := by
  have hh : e ∣ label m x y ↔ e ∣ x-y+(y-x) :=
    ⟨fun h => h.trans (Nat.gcd_dvd_right _ _),fun h' => Nat.dvd_gcd h h'⟩
  rw [hh]
  rcases Nat.le_total x y with he | he
  · rw [Nat.sub_eq_zero_of_le he,zero_add, Nat.modEq_iff_dvd' he]
  rw [Nat.sub_eq_zero_of_le he,add_zero,← Nat.modEq_iff_dvd' he]
  exact ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩

theorem two_iff {n a b : ℕ → ℕ} {i j : ℕ} : Same n {i,j} a b ↔
    label ((n i).gcd (n j)) (a i) (a j) = label ((n i).gcd (n j)) (b i) (b j) := by
  let m := (n i).gcd (n j)
  constructor
  · intro h
    have hh (e) (he : e ∣ m) : e ∣ label m (a i) (a j) ↔ e ∣ label m (b i) (b j) :=
      (divides_label he).trans ((h i (by simp) j (by simp) e (he.trans (Nat.gcd_dvd_left _ _))
        (he.trans (Nat.gcd_dvd_right _ _))).trans (divides_label he).symm)
    exact Nat.dvd_antisymm ((hh _ (Nat.gcd_dvd_left _ _)).mp (dvd_refl _))
      ((hh _ (Nat.gcd_dvd_left _ _)).mpr (dvd_refl _))
  intro he
  have hh (e) (h₁ : e ∣ n i) (h₂ : e ∣ n j) : a i ≡ a j [MOD e] ↔ b i ≡ b j [MOD e] := by
    rw [← divides_label (Nat.dvd_gcd h₁ h₂),← divides_label (Nat.dvd_gcd h₁ h₂),he]
  intro u hu v hv e hu' hv'
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with hu|hu <;> rcases hv with hv|hv <;> subst u <;> subst v
  · exact iff_of_true (Nat.ModEq.refl _) (Nat.ModEq.refl _)
  · exact hh _ hu' hv'
  · exact ⟨fun h => ((hh _ hv' hu').mp h.symm).symm,fun h => ((hh _ hv' hu').mpr h.symm).symm⟩
  exact iff_of_true (Nat.ModEq.refl _) (Nat.ModEq.refl _)

theorem two {n : ℕ → ℕ} {i j d : ℕ} (h : Private n {i,j} d) (hi : i ≠ j) :
    number n {i,j} d = ((lowSize n d i).gcd (lowSize n d j)).divisors.card := by
  let m := (lowSize n d i).gcd (lowSize n d j)
  have hp : 0 < m := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (h.pos _))
  obtain ⟨S,hs,hh,_⟩ := Orbit.exact h
  have ha (v : ↥S) : ∃ a : Vector, profile n {i,j} d a = v.val := hs.1 v.property
  choose a he using ha
  let f (z : ↥S) : ↥m.divisors :=
    ⟨label m (a z i) (a z j),Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hp.ne'⟩⟩
  have hin : Function.Injective f := by
    intro v w hfw
    have hv := (match_iff (a := a v) (b := a w) h).mpr (two_iff.mpr (congrArg Subtype.val hfw))
    rw [he,he] at hv
    exact Subtype.ext (unique h.dpos hs.2.2 v.property w.property hv
      ((rigidity h.dpos).mp ⟨PriceLe.refl rfl,PriceLe.refl rfl⟩))
  have hon : Function.Surjective f := by
    intro e
    let x := fun z => if z = i then 0 else e.val
    have hx : label m (x i) (x j) = e.val := by
      simp only [label,x,ite_eq_left rfl,ite_eq_right hi.symm,Nat.zero_sub,zero_add,
        Nat.sub_zero]
      exact Nat.gcd_eq_right (Nat.mem_divisors.mp e.property).1
    obtain ⟨y,hy,hy'⟩ := (inevitable h x hs.1).mp (hs.2.1 _ ⟨x,rfl⟩)
    let w : ↥S := ⟨_,hy⟩
    have hv := (match_iff h).mpr hy'
    have hw : profile n {i,j} d (a w) = profile n {i,j} d y := he w
    rw [← hw] at hv
    exact ⟨w,Subtype.ext ((two_iff.mp ((match_iff h).mp hv)).symm.trans hx)⟩
  have hc := Fintype.card_congr (Equiv.ofBijective f ⟨hin,hon⟩)
  rw [Fintype.card_coe,Fintype.card_coe,hh] at hc
  exact hc

end
end Frontier.Orbit
