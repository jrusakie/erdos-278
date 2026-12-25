import Frontier.Concentration
import Frontier.Capacity

/-! Cutting off a final common multiple. From one optimal surviving point
we obtain an optimum in any prescribed residue by translation. -/
namespace Frontier
open Finset Points
open scoped Classical
noncomputable section
variable {I : Type*} {n : I → ℕ} {s : Finset I} {k : ℕ}

def clear (n : I → ℕ) (s : Finset I) (a : I → ℕ) :=
  (range (spanOf n s)).filter (avoids n s a)

def MinimumHoles (n : I → ℕ) (s : Finset I) (k : ℕ) : Prop :=
  (∀ a, k ≤ (clear n s a).card) ∧ ∃ a, (clear n s a).card = k

theorem clear_size (n : I → ℕ) (s : Finset I) (a : I → ℕ) :
    (clear n s a).card = profile n s 1 a 0 := by
  rw [clear,card_filter,scalar_count]
  rfl

theorem mem_clear {a : I → ℕ} {x : ℕ} :
    x ∈ clear n s a ↔ x < spanOf n s ∧ avoids n s a x := by
  rw [clear,mem_filter,mem_range]

theorem avoid_reduced (n : I → ℕ) (s : Finset I) (a : I → ℕ) (x : ℕ) :
    avoids n s a (x % spanOf n s) ↔ avoids n s a x := by
  refine forall_congr' (fun i => forall_congr' fun hi => ?_)
  rw [Nat.mod_mod_of_dvd _ (show n i ∣ spanOf n s from dvd_lcm hi)]

theorem shift_singleton (hn : ∀ i, 0 < n i) {a : I → ℕ} {x : ℕ} (hx : clear n s a = {x})
    {z : ℕ} (hz : z < spanOf n s) :
    ∃ b, ∀ y < spanOf n s, avoids n s b y ↔ y = z := by
  let p := spanOf n s
  have hp := span_pos hn s
  have hl : x < p := (mem_clear.mp (show x ∈ clear n s a by rw [hx]; simp)).1
  let t := z+p-x
  let r := x+p-z
  have hr : r + t = p*2 := by unfold r t; change z < p at hz; omega
  have hh : z + r ≡ x [MOD p] := by
    have he : z+r = p*1+x := by unfold r; change z < p at hz; omega
    rw [he]; exact Nat.ModEq.modulus_mul_add
  let b := fun i => a i + t
  refine ⟨b,?_⟩
  intro y hy
  have he : avoids n s b y ↔ avoids n s a (y+r) := by
    unfold avoids
    refine forall_congr' (fun i => forall_congr' fun hi => not_congr ?_)
    have h₀ : b i + r ≡ a i [MOD n i] := by
      have hh₀ : b i + r = p*2 + a i := by unfold b; omega
      rw [hh₀]
      exact Nat.ModEq.modulus_mul_add.of_dvd (show n i ∣ p from dvd_lcm hi)
    exact ⟨fun h => ((show y ≡ b i [MOD n i] from h).add_right r).trans h₀,
      fun h => Nat.ModEq.add_right_cancel' r
        ((show y+r ≡ a i [MOD n i] from h).trans h₀.symm)⟩
  have hc : avoids n s a (y+r) ↔ (y+r) % p = x := by
    have ha := mem_clear (n := n) (s := s) (a := a) (x := (y+r)%p)
    rw [hx,mem_singleton,and_iff_right (Nat.mod_lt _ hp)] at ha
    exact (avoid_reduced n s a _).symm.trans ha.symm
  rw [he,hc]
  have hh' : (z+r)%p = x := Eq.trans hh (Nat.mod_eq_of_lt hl)
  exact ⟨fun h => (Nat.ModEq.add_right_cancel' r (show y+r ≡ z+r [MOD p] from
    h.trans hh'.symm)).eq_of_lt_of_lt hy hz, fun h => h ▸ hh'⟩

theorem MinimumHoles.one (hn : ∀ i, 0 < n i) (h : MinimumHoles n s 1) :
    Concentrated n s (spanOf n s) 1 := by
  refine ⟨dvd_refl _,?_,?_⟩
  · intro a
    obtain ⟨x,hx⟩ := card_pos.mp (h.1 a)
    obtain ⟨hx,hf⟩ := mem_clear.mp hx
    refine ⟨x,hx,?_⟩
    rw [profile,project_same _ hx,free,ite_eq_left hf]
  · intro z hz
    obtain ⟨a,ha⟩ := h.2
    obtain ⟨x,hx⟩ := card_eq_one.mp ha
    obtain ⟨b,hb⟩ := shift_singleton hn hx hz
    refine ⟨b,fun y hy => ?_⟩
    rw [profile,project_same _ hy,free]
    exact if_congr (hb y hy) rfl rfl

variable [DecidableEq I]

theorem append_clear {i : I} (hn : ∀ j, 0 < n j) (hd : spanOf n s ∣ n i) (a : I → ℕ) :
    clear n (s ∪ {i}) a =
      remove (expand (clear n s a) (spanOf n s) (n i)) (n i) (a i) := by
  have he : spanOf n (s ∪ {i}) = n i := by
    rw [span_union,span_one,Nat.lcm_eq_right hd]
  ext x
  rw [mem_clear,he,remove,expand,mem_filter,mem_filter,mem_range,mem_clear,
    and_iff_right (Nat.mod_lt _ (span_pos hn s)),avoid_reduced]
  simp [avoids,or_imp,forall_and,and_comm,and_left_comm]

theorem append_count {i : I} (hn : ∀ j, 0 < n j) (hd : spanOf n s ∣ n i) (a : I → ℕ) :
    let E := expand (clear n s a) (spanOf n s) (n i)
    (fibre E (n i) (a i)).card + (clear n (s ∪ {i}) a).card =
      n i / spanOf n s * (clear n s a).card := by
  dsimp only
  rw [append_clear hn hd,accounting,expand_card (show clear n s a ⊆ range (spanOf n s) from
    filter_subset _ _) hd]

theorem MinimumHoles.append (h : MinimumHoles n s k) (hn : ∀ j, 0 < n j)
    (i : I) (hi : i ∉ s) (hd : spanOf n s ∣ n i) :
    MinimumHoles n (s ∪ {i}) (n i / spanOf n s * k - 1) := by
  let p := spanOf n s
  have lower (a : I → ℕ) : n i / p * k - 1 ≤ (clear n (s ∪ {i}) a).card := by
    have hc : (fibre (expand (clear n s a) p (n i)) (n i) (a i)).card ≤ 1 :=
      (capacity (inside _ _ _) (dvd_refl _) (hn _) _).trans_eq (Nat.div_self (hn _))
    have hm := Nat.mul_le_mul_left (n i / p) (h.1 a)
    have he := append_count hn hd a
    dsimp only at he
    unfold p at hc hm ⊢
    omega
  refine ⟨lower,?_⟩
  obtain ⟨a,ha⟩ := h.2
  let E := expand (clear n s a) p (n i)
  obtain ⟨x,hx⟩ : ∃ x, E.Nonempty → x ∈ E := by
    by_cases h : E.Nonempty
    · obtain ⟨x,hx⟩ := h
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  let b := stitch s a (fun _ => x)
  have he : clear n s b = clear n s a := by
    ext z
    rw [mem_clear,mem_clear]
    unfold avoids
    apply and_congr_right
    intro _
    refine forall_congr' (fun j => forall_congr' fun hj => ?_)
    rw [show b j = a j from ite_eq_left hj]
  have hh := append_count hn hd b
  dsimp only at hh
  rw [he,show b i = x from ite_eq_right hi,ha] at hh
  have hE : E.card = n i / p * k := by
    rw [show E.card = _ from expand_card (show clear n s a ⊆ range p from filter_subset _ _) hd,ha]
  refine ⟨b,le_antisymm ?_ (lower b)⟩
  by_cases hh' : E.Nonempty
  · have hc : 0 < (fibre E (n i) x).card :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨hx hh',rfl⟩⟩
    unfold E p at hc
    omega
  · rw [← card_pos] at hh'
    unfold p at hE
    omega

end
end Frontier
