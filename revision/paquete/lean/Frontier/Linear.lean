import Frontier.Relabel

/-! Linear tests for a menu at fixed support size. -/
namespace Frontier
open Finset
open scoped Classical
noncomputable section

namespace Relabel
variable {d : ℕ} {u v : Vector} {U : Set Vector} {φ : Ink} {f : ℕ → ℕ}

theorem reindex {g : ℕ → ℕ} (h : Carries d v u f) :
    ∑ i ∈ live d u, g i = ∑ z ∈ live d v, g (f z) := by
  symm
  exact sum_bij (fun i _ => f i) (fun _ hi => h.1.1 hi)
    (fun _ hi _ hj => h.1.2.1 hi hj) (fun _ hi => by obtain ⟨x,hx,hf⟩ := h.1.2.2 hi; exact ⟨x,hx,hf⟩) (fun _ _ => rfl)

def pin (d : ℕ) (v : Vector) (x : ℕ) :=
  ((live d v).erase x).image fun z => (d,z)

theorem legal_pin (d : ℕ) (v : Vector) (x : ℕ) : Legal d (pin d v x) := by
  intro j hj
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
  exact ⟨dvd_refl _,lt (mem_of_mem_erase hz)⟩

theorem point (h : Carries d v u (push d φ)) {x : ℕ} (hx : x ∈ live d v) :
    response d u φ (pin d v x) = u (push d φ x) := by
  rw [on_live, reindex h, sum_eq_single_of_mem x hx]
  · apply ite_eq_left
    intro j hj he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    have hg : push d φ x = push d φ z := by
      exact (he.trans (Nat.mod_modEq _ _).symm).eq_of_lt_of_lt
        (lt (h.1.1 hx)) (lt (h.1.1 (mem_of_mem_erase hz)))
    exact (ne_of_mem_erase hz) (h.1.2.1 (mem_of_mem_erase hz) hx hg.symm)
  · intro y hy he
    apply ite_eq_right
    intro hm
    exact hm (d,y) (mem_image.mpr ⟨y,mem_erase.mpr ⟨he,hy⟩,rfl⟩) (Nat.mod_modEq _ _)

theorem point_base {x : ℕ} (hx : x ∈ live d v) :
    response d v Prod.snd (pin d v x) = v x := by
  have he (z : ℕ) (hz : z ∈ live d v) : push d Prod.snd z = z := Nat.mod_eq_of_lt (lt hz)
  have hc : Carries d v v (push d Prod.snd) := by
    refine ⟨⟨fun z hz => ?_,fun z hz y hy e => ?_,fun z hz => ⟨z,hz,he z hz⟩⟩,?_⟩
    · rwa [he z hz]
    · rwa [he z hz,he y hy] at e
    · intro z hz y hy
      rw [he z hz,he y hy]
      exact fun _ _ h => h
  rw [point hc hx,he _ hx]

theorem extract (hd : 0 < d) (h : PriceLe d U v)
    (hc : ∀ u ∈ U, (live d v).card ≤ (live d u).card) (w : ℕ → ℕ) :
    ∃ u ∈ U, ∃ f, Carries d v u f ∧ (∑ z ∈ live d v, w z * u (f z)) ≤
      ∑ z ∈ live d v, w z * v z := by
  let s := (live d v).sigma fun x => range (w x)
  obtain ⟨u,hu,φ,hφ,ha⟩ := force hd h s (fun z => pin d v z.1)
    (fun _ _ => legal_pin _ _ _)
  have hb := bijection hd hφ (hc u hu)
  refine ⟨u,hu,_,hb,?_⟩
  unfold s at ha
  rw [sum_sigma, sum_sigma] at ha
  simp only [sum_const,card_range,smul_eq_mul] at ha
  refine le_trans (le_of_eq ?_) (le_trans ha (le_of_eq ?_))
  · exact sum_congr rfl fun z hz => by rw [point hb hz]
  · exact sum_congr rfl fun z hz => by rw [point_base hz]

/-- Every label on a nonempty class follows f. Empty classes are arbitrary. -/
theorem ink (h : Carries d v u f) :
    ∃ φ : Ink, ∀ T, Legal d T → ∀ z ∈ live d v,
      Miss T φ (f z) → Miss T Prod.snd z := by
  let p := fun (j : Atom) (x : ℕ) => x ∈ live d v ∧ x ≡ j.2 [MOD j.1]
  let φ : Ink := fun j => if hj : ∃ x, p j x then f hj.choose else 0
  refine ⟨φ,?_⟩
  intro T hT z hz hm j hj he
  have ha : ∃ x, p j x := ⟨z,hz,he⟩
  apply hm j hj
  unfold φ
  rw [dite_eq_left ha]
  exact h.2 z hz ha.choose ha.choose_spec.1 j.1 (hT j hj).1
    (he.trans ha.choose_spec.2.symm)

def load (m : ℕ) (T : ℕ → Test) (z : ℕ) :=
  ((range m).filter fun i => Miss (T i) Prod.snd z).card

theorem pay (m : ℕ) (T : ℕ → Test) (s : Finset ℕ) (g : ℕ → ℕ) :
    (∑ z ∈ s, load m T z * g z) =
    ∑ i ∈ range m, ∑ z ∈ s, if Miss (T i) Prod.snd z then g z else 0 := by
  rw [sum_comm (s := range m)]
  apply sum_congr rfl
  intro z _
  rw [← sum_filter]
  simp [load]

theorem linear (hd : 0 < d) (hc : ∀ u ∈ U, (live d v).card ≤ (live d u).card) :
    PriceLe d U v ↔ ∀ w : ℕ → ℕ, ∃ u ∈ U, ∃ f, Carries d v u f ∧
      (∑ z ∈ live d v, w z * u (f z)) ≤ ∑ z ∈ live d v, w z * v z := by
  refine ⟨fun h => extract hd h hc,?_⟩
  intro h m T hT
  obtain ⟨u,hu,f,hf,hle⟩ := h (load m T)
  obtain ⟨φ,hφ⟩ := ink hf
  refine ⟨u,hu,φ,?_⟩
  rw [pay m T _ (fun z => u (f z)), pay] at hle
  apply le_trans _ (le_trans hle (le_of_eq _))
  · refine sum_le_sum fun i hi => ?_
    rw [on_live, reindex hf]
    refine sum_le_sum fun z hz => ?_
    by_cases hm : Miss (T i) φ (f z)
    · rw [ite_eq_left hm,ite_eq_left (hφ _ (hT i (mem_range.mp hi)) z hz hm)]
    · rw [ite_eq_right hm]
      exact Nat.zero_le _
  · exact sum_congr rfl fun _ _ => (on_live ..).symm

end Relabel
end
end Frontier
