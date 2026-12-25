import Frontier.Antichain

/-! A structural equality case and a width bound for a common class
of cuts. Each new row can be centred on a single surviving fibre. -/
namespace Frontier
open Finset
variable {I : Type*} {n : I → ℕ} {s : Finset I} {d k : ℕ}

structure Concentrated (n : I → ℕ) (s : Finset I) (d k : ℕ) : Prop where
  divides : d ∣ spanOf n s
  lower : ∀ a, ∃ z < d, k ≤ profile n s d a z
  attain : ∀ z < d, ∃ a, ∀ y < d, profile n s d a y = if y = z then k else 0

theorem profile_total (hd : 0 < d) (n : I → ℕ) (s : Finset I) (a : I → ℕ) :
    profile n s 1 a 0 = ∑ z ∈ range d, profile n s d a z := by
  have he := congrFun (project_project (p := spanOf n s) hd (one_dvd _) (free n s a)) 0
  simpa only [profile,project,Nat.mod_one,↓reduceIte] using he.symm

theorem project_same (F : Vector) {y : ℕ} (hy : y < d) : project d d F y = F y := by
  rw [project]
  calc
    _ = ∑ x ∈ range d, if x = y then F x else 0 := by
      apply sum_congr rfl
      intro x hx
      rw [Nat.mod_eq_of_lt (mem_range.mp hx)]
    _ = _ := by rw [sum_ite_eq', ite_eq_left (mem_range.mpr hy)]

variable [DecidableEq I]

theorem Concentrated.optimum {T : Plan I} (h : Concentrated n T.rows d k)
    (hn : ∀ i, 0 < n i) (ht : T.Valid) : holes n T = k := by
  have hd := Nat.pos_of_dvd_of_pos h.divides (span_pos hn _)
  obtain ⟨hl,hu⟩ := root_optimal hn T ht
  obtain ⟨a,ha⟩ := h.attain 0 hd
  apply le_antisymm
  · apply (hu a).trans_eq
    rw [profile_total hd]
    rw [sum_congr rfl (fun z hz => ha z (mem_range.mp hz)),sum_ite_eq',
      ite_eq_left (mem_range.mpr hd)]
  · obtain ⟨z,hz,hk⟩ := h.lower (witness n T)
    rw [← hl,profile_total hd]
    exact hk.trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hz))

theorem Concentrated.width {T : Plan I} (h : Concentrated n T.rows d k)
    (hn : ∀ i, 0 < n i) (ht : T.Valid) : (table n T d).length ≤ d := by
  choose w hw using fun i : Fin d => h.attain i.val i.isLt
  have hh : ∀ a, ∃ i, Below d (profile n T.rows d (w i)) (profile n T.rows d a) := by
    intro a
    obtain ⟨z,hz,he⟩ := h.lower a
    refine ⟨⟨z,hz⟩,?_⟩
    intro y hy
    rw [hw _ _ hy]
    split
    · next hyz => exact hyz.symm ▸ he
    · exact Nat.zero_le _
  exact (width_le hn ht h.divides w hh).trans_eq (Fintype.card_fin _)

theorem private_step (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n s) (i : I)
    (hg : (spanOf n s).gcd (n i) ∣ d) (a : I → ℕ) {y : ℕ} (hy : y < d) :
    let g := (spanOf n s).gcd (n i)
    profile n (s ∪ {i}) d a y =
      profile n s d a y * (n i / g - if y % g = a i % g then 1 else 0) := by
  let p := spanOf n s
  let g := p.gcd (n i)
  have he : d ∣ spanOf n (s ∪ {i}) := by
    rw [span_union]
    exact hd.trans (Nat.dvd_lcm_left _ _)
  have hl : middle p (n i) d = d := Nat.lcm_eq_right hg
  have hp : p.gcd d = d := Nat.gcd_eq_right hd
  have hr : (n i).gcd d = g := Nat.dvd_antisymm
    (Nat.dvd_gcd ((Nat.gcd_dvd_right _ _).trans hd) (Nat.gcd_dvd_left _ _))
    (Nat.dvd_gcd (Nat.gcd_dvd_right _ _) hg)
  have h₀ : 0 < g := Nat.gcd_pos_of_pos_right _ (hn _)
  have hm := congrFun (profile_merge hn s {i} he a) y
  dsimp only [p,g] at hl hr hp h₀
  simp only [span_one,combine,hl,hr,hp,project_same _ hy, Nat.mod_eq_of_lt hy,
    profile_one hn i (Nat.gcd_dvd_right (spanOf n s) _),unitVec, ite_eq_left (Nat.mod_lt y h₀)] at hm
  exact hm

theorem Concentrated.extend (h : Concentrated n s d k) (hn : ∀ i, 0 < n i)
    (i : I) (hi : i ∉ s) (hg : (spanOf n s).gcd (n i) ∣ d) :
    Concentrated n (s ∪ {i}) d (k * (n i / (spanOf n s).gcd (n i) - 1)) := by
  refine ⟨?_,?_,?_⟩
  · rw [span_union]
    exact h.divides.trans (Nat.dvd_lcm_left _ _)
  · intro a
    obtain ⟨z,hz,hk⟩ := h.lower a
    refine ⟨z,hz,?_⟩
    rw [private_step hn h.divides _ hg _ hz]
    apply Nat.mul_le_mul hk
    split <;> omega
  · intro z hz
    obtain ⟨a,ha⟩ := h.attain z hz
    let b := stitch s a (fun _ => z)
    have he : profile n s d b = profile n s d a :=
      agree n s (fun _ hj => ite_eq_left hj) d
    have hb : b i = z := ite_eq_right hi
    refine ⟨b,?_⟩
    intro y hy
    rw [private_step hn h.divides _ hg _ hy,he,hb,ha _ hy]
    by_cases h : y = z <;> simp [h]

end Frontier
