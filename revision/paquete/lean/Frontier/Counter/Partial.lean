import Frontier.Linear

/-! A sufficient comparison using weighted partial injections. This
criterion is stricter than the test by all lists of shared labels. -/
namespace Frontier.Partial
open Finset Relabel
open scoped Classical
noncomputable section
variable {d : ℕ} {a b : Vector} {U : Set Vector} {f : Vector}

def Pull (d : ℕ) (a b f : Vector) :=
  (∀ x ∈ live d a, f x ∈ live d b) ∧
  ∀ x ∈ live d a, ∀ y ∈ live d a, ∀ e, e ∣ d → f x ≡ f y [MOD e] → x ≡ y [MOD e]

def charge (d : ℕ) (a f w : Vector) := ∑ x ∈ live d a, w (f x) * a x
def Pass (d : ℕ) (U : Set Vector) (b : Vector) :=
  ∀ w : Vector, ∃ a ∈ U, ∃ f, Pull d a b f ∧ charge d a f w ≤ charge d b id w

theorem injection (h : Pull d a b f) : Set.InjOn f (↑(live d a)) := by
  intro x hx y hy he
  exact (h.2 x hx y hy d (dvd_refl _) (by rw [he])).eq_of_lt_of_lt (lt hx) (lt hy)

theorem adequate (h : Pass d U b) : PriceLe d U b := by
  intro m T hT
  obtain ⟨a,ha,f,hf,hw⟩ := h (load m T)
  let p := fun (j : Atom) (x : ℕ) => x ∈ live d a ∧ f x ≡ j.2 [MOD j.1]
  let φ : Ink := fun j => if hj : ∃ x, p j x then hj.choose else 0
  have hh (i : ℕ) (hi : i < m) (x : ℕ) (hx : x ∈ live d a)
      (hm : Miss (T i) φ x) : Miss (T i) Prod.snd (f x) := by
    intro j hj he
    have hc : ∃ x, p j x := ⟨x,hx,he⟩
    apply hm j hj
    unfold φ
    rw [dite_eq_left hc]
    exact hf.2 x hx _ hc.choose_spec.1 j.1 (hT i hi j hj).1 (he.trans hc.choose_spec.2.symm)
  refine ⟨a,ha,φ,?_⟩
  apply le_trans _ (hw.trans_eq _)
  · unfold invoice charge
    simp only [on_live]
    rw [sum_comm]
    refine sum_le_sum fun x hx => ?_
    have he : load m T (f x) * a x =
        ∑ i ∈ range m, if Miss (T i) Prod.snd (f x) then a x else 0 := by
      rw [← sum_filter]
      simp [load]
    rw [he]
    refine sum_le_sum fun i hi => ?_
    by_cases hm : Miss (T i) φ x
    · rw [ite_eq_left hm,ite_eq_left (hh i (mem_range.mp hi) x hx hm)]
    rw [ite_eq_right hm]
    exact Nat.zero_le _
  simpa only [charge,id,invoice,on_live] using pay m T (live d b) b

end
end Frontier.Partial
