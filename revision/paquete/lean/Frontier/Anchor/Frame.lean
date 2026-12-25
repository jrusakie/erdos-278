import Frontier.Anchor.Lock
import Frontier.Compact.Monotone

/-! Several coordinates can be prescribed at once. Their lcm need
only contain all pairwise intersections of the original rows. -/
namespace Frontier.Anchor
open Finset Orbit
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
variable {D : Finset ℕ} {G : ℕ → Finset I}

structure Frame (n : I → ℕ) (s : Finset I) (d : ℕ)
    (D : Finset ℕ) (G : ℕ → Finset I) : Prop where
  blocks : ∀ q ∈ D, Block n s d q (G q)
  fills : ∀ q ∈ D, (G q).card + 1 = q
  covers : d = spanOf (fun i : ↥D => i.val) univ
  apart : ∀ q ∈ D, ∀ t ∈ D, q ∣ t → q = t

def Arranged (n : I → ℕ) (s : Finset I) (d : ℕ)
    (D : Finset ℕ) (G : ℕ → Finset I) (a : I → ℕ) :=
  ∀ q ∈ D, Separate n s d q (G q) a

def Meet (n : I → ℕ) (d : ℕ) (D : Finset ℕ) (G : ℕ → Finset I) (i j : I) :=
  ∀ q ∈ D, q ∣ low n d i → q ∣ low n d j → i ∉ G q ∧ j ∉ G q

theorem common (hp : Private n s d) (hi : i ∈ s) (hj : j ∈ s) (hn : i ≠ j) :
    (n i).gcd (n j) ∣ d := by
  have hh (i : I) : n i ∣ d * rest n d i := by
    unfold rest
    rw [← Nat.mul_div_assoc d (Nat.gcd_dvd_left _ _),mul_comm d,← Nat.lcm_eq_mul_div]
    exact Nat.dvd_lcm_left _ _
  have hg := Nat.dvd_gcd ((Nat.gcd_dvd_left (n i) (n j)).trans (hh i))
    ((Nat.gcd_dvd_right _ _).trans (hh j))
  rwa [Nat.gcd_mul_left,(hp.sep _ hi _ hj hn).gcd_eq_one,mul_one] at hg

theorem assemble (h : Frame n s d D G) {r x y : ℕ} (hr : r ∣ d)
    (he : ∀ q ∈ D, x ≡ y [MOD q.gcd r]) : x ≡ y [MOD r] := by
  let f := fun q : ↥D => q.val
  let g := fun q : ↥D => (f q).gcd r
  have hf : ∀ q : ↥D, 0 < f q := fun q => Nat.zero_lt_of_lt (h.blocks _ q.property).large
  have hg : (spanOf f (∅ ∪ univ)).gcd r ∣ spanOf g univ := by
    apply gcd_union_cap hf (by simp)
    exact fun q hq => dvd_lcm hq
  rw [empty_union,show spanOf f univ = d from h.covers.symm,Nat.gcd_eq_right hr] at hg
  exact (agree_lcm (n:=g) (s:=univ) |>.mp (fun q _ => he _ q.property)).of_dvd hg

theorem meeting (hp : Private n s d) (h : Frame n s d D G) (ha : Arranged n s d D G a)
    (hi : i ∈ s) (hj : j ∈ s) (hn : i ≠ j) :
    a i ≡ a j [MOD (n i).gcd (n j)] ↔ Meet n d D G i j := by
  constructor
  · intro hm q hq h₁ h₂
    have hc := hm.of_dvd (Nat.dvd_gcd (h₁.trans (Nat.gcd_dvd_left _ _))
      (h₂.trans (Nat.gcd_dvd_left _ _)))
    exact ⟨fun hx => ha _ hq j hj h₂ i hx hn.symm hc.symm,fun hx => ha _ hq i hi h₁ j hx hn hc⟩
  intro hm
  let r := (n i).gcd (n j)
  have he := common hp hi hj hn
  apply assemble h he
  intro q hq
  have h₁ : r ∣ low n d i := Nat.dvd_gcd (Nat.gcd_dvd_left _ _) he
  have h₂ : r ∣ low n d j := Nat.dvd_gcd (Nat.gcd_dvd_right _ _) he
  have ha' := h.blocks q hq
  rcases ha'.slots i hi with hu|hu
  · rcases ha'.slots j hj with hv|hv
    · obtain ⟨hu',hv'⟩ := hm _ hq hu hv
      exact (same ha' (h.fills q hq) (ha _ hq) hi hu hu' hj hv hv').of_dvd (Nat.gcd_dvd_left _ _)
    rw [(hv.of_dvd_left h₂).symm.gcd_eq_one]
    simp [Nat.ModEq,Nat.mod_one]
  rw [(hu.of_dvd_left h₁).symm.gcd_eq_one]
  simp [Nat.ModEq,Nat.mod_one]

end
end Frontier.Anchor
