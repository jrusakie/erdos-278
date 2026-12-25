import Frontier.PriceRules

/-! A parent price is evaluated by observing a child through a single set
of exterior marks. The tests switch subsets of those rows on and off. -/
namespace Frontier
open Finset
open scoped Classical
noncomputable section

theorem correlate {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (F G : Vector) :
    (∑ x ∈ range (p.lcm q), F (x % p) * G (x % q)) =
    ∑ x ∈ range q, project p (p.gcd q) F (x % p.gcd q) * G x := by
  let d := p.gcd q
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hp
  have he : middle p q 1 = d := Nat.lcm_one_right _
  have hl : p.gcd d = d := Nat.gcd_eq_right (Nat.gcd_dvd_left _ _)
  have hr : q.gcd d = d := Nat.gcd_eq_right (Nat.gcd_dvd_right _ _)
  have ht := congrFun (combine_exact hp hq (one_dvd _) F G) 0
  unfold combine at ht
  simp only [he, hl, hr, project, Nat.mod_one, ↓reduceIte] at ht
  exact ht.symm.trans (scalar_dot hd q (project p d F) G)

variable {I : Type*}

def withTests (n : I → ℕ) : I ⊕ Atom → ℕ := Sum.elim n Prod.fst

theorem add_tests (n : I → ℕ) (s : Finset I) (T : Test) (b : I → ℕ) (φ : Ink)
    (x : ℕ) :
    avoids (withTests n) (s.disjSum T) (Sum.elim b φ) x ↔ avoids n s b x ∧ Miss T φ x := by
  constructor
  · intro h
    exact ⟨fun i hi => h (.inl i) (mem_disjSum.mpr (Or.inl ⟨i,hi,rfl⟩)),
      fun j hj => h (.inr j) (mem_disjSum.mpr (Or.inr ⟨j,hj,rfl⟩))⟩
  · rintro ⟨h,k⟩ a ha
    rcases mem_disjSum.mp ha with ⟨i,hi,rfl⟩ | ⟨j,hj,rfl⟩
    · exact h i hi
    · exact k j hj

theorem avoids_mod {n : I → ℕ} {t : Finset I} {q : ℕ}
    (hn : ∀ i ∈ t, n i ∣ q) (b : I → ℕ) (x : ℕ) :
    avoids n t b (x % q) ↔ avoids n t b x := by
  refine forall_congr' (fun i => forall_congr' fun hi => ?_)
  rw [Nat.mod_mod_of_dvd _ (hn i hi)]

theorem miss_mod {d : ℕ} {T : Test} (hT : Legal d T) (φ : Ink) (x : ℕ) :
    Miss T φ (x % d) ↔ Miss T φ x := by
  unfold Miss
  refine forall_congr' (fun i => forall_congr' fun hi => ?_)
  unfold Nat.ModEq
  rw [Nat.mod_mod_of_dvd _ (hT i hi).1]

theorem see_profile {q d : ℕ} (hd : 0 < d) {T : Test} (hT : Legal d T) (φ : Ink)
    (F : Vector) :
    response d (project q d F) φ T =
      ∑ x ∈ range q, if Miss T φ x then F x else 0 := by
  have he : response d (project q d F) φ T =
      ∑ y ∈ range d, ∑ x ∈ range q, if x % d = y then
        (if Miss T φ y then F x else 0) else 0 := by
    apply sum_congr rfl
    intro y _
    by_cases h : Miss T φ y <;> simp [h, project]
  rw [he,sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_ite_eq, ite_eq_left (mem_range.mpr (Nat.mod_lt x hd))]
  exact if_congr (miss_mod hT φ x) rfl rfl

theorem ext_period (n : I → ℕ) (t : Finset I) {d : ℕ} {T : Test} (hT : Legal d T)
    (i : I ⊕ Atom) (hi : i ∈ t.disjSum T) :
    withTests n i ∣ (spanOf n t).lcm d := by
  rcases mem_disjSum.mp hi with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
  · exact (show n j ∣ spanOf n t from dvd_lcm hj).trans (Nat.dvd_lcm_left _ _)
  · exact (hT j hj).1.trans (Nat.dvd_lcm_right _ _)

variable [DecidableEq I] {n : I → ℕ} {s t : Finset I} {d : ℕ}

theorem split_test (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : d ∣ spanOf n (s ∪ t)) (a b : I → ℕ) (φ : Ink) {T : Test} (hT : Legal d T) :
    let p := spanOf n s
    let q := (spanOf n t).lcm d
    response d (profile n (s ∪ t) d (stitch s a b)) φ T =
      observe (withTests n) (t.disjSum T) q (fun x => profile n s (p.gcd q) a (x % p.gcd q))
        (Sum.elim b φ) := by
  dsimp only
  let p := spanOf n s
  let q := (spanOf n t).lcm d
  let G := free (withTests n) (t.disjSum T) (Sum.elim b φ)
  have hd0 := Nat.pos_of_dvd_of_pos hd (span_pos hn _)
  have hq : 0 < q := Nat.lcm_pos (span_pos hn t) hd0
  have he : p.lcm q = spanOf n (s ∪ t) := by
    rw [span_union] at hd
    exact (Nat.lcm_assoc _ _ _).symm.trans ((Nat.lcm_eq_left hd).trans (span_union n s t).symm)
  have ha (x : ℕ) : avoids n s (stitch s a b) x ↔ avoids n s a x := by
    unfold avoids stitch
    exact forall_congr' (fun i => forall_congr' (fun hi => by rw [ite_eq_left hi]))
  have hb (x : ℕ) : avoids n t (stitch s a b) x ↔ avoids n t b x := by
    unfold avoids stitch
    exact forall_congr' (fun i => forall_congr' (fun hi => by
      rw [ite_eq_right (fun hs => disjoint_left.mp hst hs hi)]))
  unfold profile
  rw [see_profile hd0 hT]
  apply Eq.trans _ ((correlate (span_pos hn s) hq (free n s a) G).trans ?_)
  · rw [he]
    apply sum_congr rfl
    intro x _
    rw [free_mod, free_mul]
    unfold G free
    rw [avoids_mod (ext_period n t hT), add_tests, ha, hb]
    by_cases h : Miss T φ x <;> simp [h]
  · unfold G observe free
    apply sum_congr rfl
    intro x _
    split <;> simp [q]

theorem split_invoice (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : d ∣ spanOf n (s ∪ t)) (a b : I → ℕ) (φ : Ink)
    (m : ℕ) (T : ℕ → Test) (hT : ∀ z < m, Legal d (T z)) :
    let p := spanOf n s
    let q := (spanOf n t).lcm d
    invoice d (profile n (s ∪ t) d (stitch s a b)) φ m T =
      ∑ z ∈ range m, observe (withTests n) (t.disjSum (T z)) q
        (fun x => profile n s (p.gcd q) a (x % p.gcd q)) (Sum.elim b φ) :=
  sum_congr rfl (fun z hz => split_test hn hst hd a b φ (hT z (mem_range.mp hz)))

end
end Frontier
