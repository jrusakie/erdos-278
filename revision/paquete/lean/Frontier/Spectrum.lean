import Frontier.Families
import Frontier.Barrier.Unique

/-! A small table even when there are exponentially many distinct answers
to the fixed-placement question. -/
namespace Frontier.Family
open Finset Barrier
variable {s t a : Finset ℕ} {d : ℕ}

theorem long_size (hd : 1 < d) {p : ℕ} (hp : 1 < p) : size (d*p) = d*p :=
  max_eq_right (Nat.mul_pos (by omega) (by omega))

theorem fresh (hd : 1 < d) (hs : spanOf size s = d) {p : ℕ} (hp : 1 < p) : d*p ∉ s := by
  intro hi
  have hh := Nat.le_of_dvd (span_pos positive s)
    (show size (d*p) ∣ spanOf size s from dvd_lcm hi)
  rw [hs,long_size hd hp] at hh
  exact (lt_mul_of_one_lt_right (by omega : 0 < d) hp).not_ge hh

theorem private_gcd (hd : 1 < d) (hs : spanOf size s = d) {p : ℕ} (hp : p ∉ t)
    (ht : Independent (insert p t)) :
    (spanOf size (s ∪ t.image (d * ·))).gcd (size (d*p)) = d := by
  rw [long_size hd (ht.large p (mem_insert_self _ _))]
  have hh : d ∣ spanOf size (s ∪ t.image (d * ·)) := by
    rw [span_union,hs]
    exact Nat.dvd_lcm_left _ _
  apply Nat.dvd_antisymm _ (Nat.dvd_gcd hh (Nat.dvd_mul_right _ _))
  refine gcd_union_cap positive (by rw [hs]; exact Nat.gcd_dvd_left _ _) ?_
  intro j hj
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
  have hl := ht.sep q (mem_insert_of_mem hq) p (mem_insert_self _ _) (fun e => hp (e ▸ hq))
  rw [long_size hd (ht.large q (mem_insert_of_mem hq)),Nat.gcd_mul_left,hl.gcd_eq_one,
    Nat.mul_one]

theorem fixed_word (hd : 1 < d) (hs : spanOf size s = d) (ht : Independent t)
    (x : ℕ → ℕ) (hx : ∀ p ∈ t, x (d*p) = assignment a p)
    (h₀ : ∀ z < d, profile size s d x z = if z=0 then 1 else 0) {z : ℕ} (hz : z < d) :
    profile size (s ∪ t.image (d * ·)) d x z = if z=0 then part t a else 0 := by
  induction t using Finset.induction_on with
  | empty => simpa [part] using h₀ z hz
  | @insert p t hp ih =>
    have hp' := ht.large p (mem_insert_self _ _)
    have h' : Independent t := ⟨fun i hi => ht.large i (mem_insert_of_mem hi),
      fun i hi j hj => ht.sep i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)⟩
    have hh : d ∣ spanOf size (s ∪ t.image (d * ·)) := by
      rw [span_union,hs]
      exact Nat.dvd_lcm_left _ _
    have hg := private_gcd hd hs hp ht
    have he := private_step positive hh (d*p) (dvd_of_eq hg) x hz
    dsimp only at he
    rw [hg,ih h' (fun i hi => hx i (mem_insert_of_mem hi)),long_size hd hp',
      Nat.mul_div_cancel_left _ (by omega : 0 < d),hx p (mem_insert_self _ _)] at he
    rw [image_insert,show s ∪ insert (d*p) (t.image (d * ·)) =
      (s ∪ t.image (d * ·)) ∪ {d*p} by ext; simp,he]
    by_cases hz' : z=0
    · by_cases ha : p ∈ a <;>
        simp [part,prod_insert hp,hz',assignment,ha,Nat.mod_eq_of_lt hd,Nat.mul_comm]
    · simp [hz']

theorem attain_part (hd : 1 < d) (hs : spanOf size s = d) (hc : MinimumHoles size s 1)
    (ht : Independent t) (a : Finset ℕ) :
    ∃ x, (clear size (s ∪ t.image (d * ·)) x).card = part t a := by
  have hp : 0 < d := by omega
  have hh := hc.one positive
  rw [hs] at hh
  obtain ⟨b,hb⟩ := hh.attain 0 hp
  let x (i : ℕ) := if i ∈ s then b i else assignment a (i / d)
  have he (p : ℕ) (hm : p ∈ t) : x (d*p) = assignment a p := by
    unfold x
    rw [ite_eq_right (fresh hd hs (ht.large _ hm)),Nat.mul_div_cancel_left _ hp]
  have h₀ : profile size s d x = profile size s d b :=
    agree size s (fun i h => ite_eq_left h) d
  refine ⟨x,?_⟩
  rw [clear_size,profile_total hp]
  rw [sum_congr rfl (fun z hz => fixed_word hd hs ht x he
    (by rw [h₀]; exact hb) (mem_range.mp hz)),sum_ite_eq',ite_eq_left (mem_range.mpr hp)]

theorem distinct_counts (h : ℕ) (ht : Independent t) (U : Finset ℕ)
    (hu : ∀ x, (clear size (seed h ∪ t.image (D h * ·)) x).card ∈ U) :
    2^t.card ≤ U.card := by
  obtain ⟨hs,hc⟩ := seed_theorem h
  have hd : 1 < D h := by unfold D; have := Nat.two_pow_pos h; omega
  have he : t.powerset.image (part t) ⊆ U := by
    intro k hk
    obtain ⟨a,_,rfl⟩ := mem_image.mp hk
    obtain ⟨x,hx⟩ := attain_part hd hs hc ht a
    rw [← hx]
    exact hu x
  have hi : Set.InjOn (part t) ↑t.powerset :=
    fun _ ha _ hb => identify ht (mem_powerset.mp ha) (mem_powerset.mp hb)
  have hc' := card_le_card he
  rwa [card_image_of_injOn hi,card_powerset] at hc'

end Frontier.Family
