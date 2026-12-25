import Frontier.Orbit.Prime

/-! If one child allows the smaller test, all dependence on its stored
labels can be postponed to recovery. The pairing uses profiles alone. -/
namespace Frontier.Orbit
open Finset Relabel Menu
open scoped Classical
noncomputable section
variable {I : Type*} {n a : I → ℕ} {s t : Finset I} {d : ℕ} {L R : Set (I → ℕ)}

def Simple (n : I → ℕ) (s : Finset I) (d : ℕ) (L : Set (I → ℕ)) :=
  d.Prime ∨ ∀ a ∈ L, 0 < volume d (profile n s d a)

theorem weighted (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n s) (h : Simple n s d L) :
    Supports n s d L ↔ ∀ a, Tests d (profile n s d '' L) (profile n s d a) := by
  have hp := Nat.pos_of_dvd_of_pos hd (span_pos hn s)
  refine ⟨fun hl a => ?_,fun hl a => sufficient hp (hl a)⟩
  rcases h with hp' | hh
  · exact prime_case hp' (hl a)
  refine full_case hp ?_ (hl a)
  rintro _ ⟨b,hb,rfl⟩
  exact hh _ hb

def moved (n : I → ℕ) (s : Finset I) (d : ℕ) (L : Set (I → ℕ)) :=
  {b | ∃ a ∈ L, ∃ f, Motion d f ∧ ∀ x < d, profile n s d b x = profile n s d a (f x)}

theorem pay_once (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n s)
    (h : Simple n s d L) (hl : Supports n s d L) (a : I → ℕ) (w : Vector) :
    ∃ b ∈ moved n s d L, bill d w (profile n s d b) ≤ bill d w (profile n s d a) := by
  obtain ⟨_,⟨c,hc,rfl⟩,f,hf,he⟩ := (weighted hn hd h).mp hl a w
  obtain ⟨b,hb⟩ := lift hn hd hf c
  refine ⟨b,⟨c,hc,f,hf,hb⟩,le_trans (le_of_eq ?_) he⟩
  exact sum_congr rfl fun x hx => congrArg (w x * ·) (hb _ (mem_range.mp hx))

theorem prices_once {J : Type*} (hd : 0 < d) (r : J → ℕ) (q m : ℕ) (S : ℕ → Finset J)
    (b : J → ℕ) :
    ∃ w, ∀ v : Vector, (∑ i ∈ range m, observe r (S i) q (fun x => v (x%d)) b) = bill d w v := by
  let F (i) := free r (S i) b
  let w (x) := ∑ i ∈ range m, project q d (F i) x
  refine ⟨w,fun v => ?_⟩
  unfold bill w
  simp_rw [sum_mul]
  rw [sum_comm (s := range d)]
  apply sum_congr rfl
  intro i _
  refine Eq.trans ?_ (Eq.trans (scalar_dot hd q v (F i)).symm ?_)
  · unfold observe
    apply sum_congr rfl
    intro x _
    by_cases h : avoids r (S i) b x <;> simp [F,free,h]
  apply sum_congr rfl
  intro x hx
  rw [Nat.mod_eq_of_lt (mem_range.mp hx),Nat.mul_comm]

variable [DecidableEq I]

def pairs (s : Finset I) (L R : Set (I → ℕ)) := {z | ∃ a ∈ L, ∃ b ∈ R, z = stitch s a b}

theorem join (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : d ∣ spanOf n (s ∪ t))
    (hl : Supports n s (transfer n s t d) L)
    (hr : Supports n t (transfer n t s d) R)
    (hs : Simple n t (transfer n t s d) R) :
    Supports n (s ∪ t) d (pairs s L (moved n t (transfer n t s d) R)) := by
  intro z m T hT
  obtain ⟨a,ha,c,φ,_,h₁⟩ := shift_left hn hst hd z z Prod.snd m T hT hl
  have hdt : d ∣ spanOf n (t ∪ s) := by rwa [union_comm]
  have hg : transfer n t s d ∣ spanOf n t := Nat.gcd_dvd_left _ _
  have hp := Nat.pos_of_dvd_of_pos hg (span_pos hn _)
  obtain ⟨w,hw⟩ := prices_once hp (withTests n) ((spanOf n s).lcm d) m
    (fun j => s.disjSum (T j)) (Sum.elim a φ)
  obtain ⟨b,hb,h₂⟩ := pay_once hn hg hs hr c w
  refine ⟨_,⟨stitch s a b,⟨a,ha,b,hb,rfl⟩,rfl⟩,φ,?_⟩
  rw [Cut.stitch_self] at h₁
  apply le_trans _ h₁
  rw [reverse_stitch hst a b,reverse_stitch hst a c,split_invoice hn hst.symm hdt b a φ m T hT,
    split_invoice hn hst.symm hdt c a φ m T hT]
  exact (hw (profile n t (transfer n t s d) b)).trans_le
    (h₂.trans_eq (hw (profile n t (transfer n t s d) c)).symm)

end
end Frontier.Orbit
