import Frontier.Menu.Canonical
import Frontier.Families
import Frontier.Cut.Product

/-! Essential records are exactly the classes that can be forced in
*every* maximizing placement of a union of genuine sets of moduli. -/
namespace Frontier.Menu
open Finset Relabel Separation
open scoped Classical
noncomputable section

theorem supports_iff {I : Type*} (n : I → ℕ) (s : Finset I) (d : ℕ) (L : Set (I → ℕ)) :
    Supports n s d L ↔ Generates d (profile n s d '' L) (universeOf n s d) := by
  constructor
  · rintro h _ ⟨a,rfl⟩
    exact h a
  exact fun h a => h _ ⟨a,rfl⟩

variable {s t : Finset ℕ} {d k : ℕ} {v : Vector} {S : Finset Vector}

theorem far_away (hk : spanOf Family.size s ≤ k) (ht : ∀ i ∈ t, k < i) : Disjoint s t := by
  refine disjoint_left.mpr fun i hi hi' => ?_
  have h : Family.size i ∣ spanOf Family.size s := dvd_lcm hi
  exact (ht i hi').not_ge ((le_max_right 1 i).trans ((Nat.le_of_dvd
    (span_pos Family.positive s) h).trans hk))

theorem count (ht : ∀ i ∈ t, k < i) (hst : Disjoint s t)
    (hg : (spanOf Family.size s).gcd (spanOf id t) = d) (a b : ℕ → ℕ) :
    (clear Family.size (s ∪ t) (stitch s a b)).card =
      observe id t (spanOf id t) (fun x => profile Family.size s d a (x%d)) b := by
  have he (i) (hi : i ∈ t) : Family.size i = id i :=
    max_eq_right (Nat.zero_lt_of_lt (ht i hi))
  have hl : spanOf Family.size t = spanOf id t := by
    refine Nat.dvd_antisymm (lcm_dvd ?_) (lcm_dvd ?_)
    · intro i hi
      rw [he i hi]
      exact dvd_lcm hi
    · intro i hi
      rw [← he i hi]
      exact dvd_lcm hi
  have hx := observe_glue Family.positive hst a b
  dsimp only at hx
  rw [clear_size,hx,hl,hg]
  apply sum_congr rfl
  intro x _
  have hh : avoids Family.size t b x ↔ avoids id t b x :=
    forall_congr' fun i => forall_congr' fun hi => by rw [he i hi]
  simp only [hh]

def Best (s : Finset ℕ) (a : ℕ → ℕ) :=
  ∀ c, (clear Family.size s a).card ≤ (clear Family.size s c).card

theorem retained (hd : d ∣ spanOf Family.size s)
    (h : Basis d (universeOf Family.size s d) S) (ht : ∀ i ∈ t, k < i)
    (hm : spanOf id t ∈ t) (hst : Disjoint s t)
    (hg : (spanOf Family.size s).gcd (spanOf id t) = d) :
    ∃ a, Best (s ∪ t) a ∧ profile Family.size s d a ∈ S := by
  obtain ⟨H,hl,a,ha⟩ := Cut.available Family.positive (s ∪ t)
  have he := (Packing.exact_sets (k := k) (span_pos Family.positive s) hd).mpr
    (h.2.1 _ ⟨a,rfl⟩)
  obtain ⟨u,hu,b,hb⟩ := he t ht hm hg a
  obtain ⟨c,rfl⟩ := h.1 hu
  rw [← count ht hst hg, ← count ht hst hg, Cut.stitch_self,ha] at hb
  refine ⟨stitch s c b,fun f => hb.trans (hl f),?_⟩
  have hx : ∀ i ∈ s, stitch s c b i = c i := fun i hi => ite_eq_left hi
  rw [agree Family.size s hx]
  exact hu

theorem physical (hd : d ∣ spanOf Family.size s)
    (h : Basis d (universeOf Family.size s d) S)
    (hv : v ∈ universeOf Family.size s d) (hk : spanOf Family.size s ≤ k) :
    (∃ z ∈ S, Equivalent d v z) ↔
      ∃ t : Finset ℕ, (∀ i ∈ t, k < i) ∧ spanOf id t ∈ t ∧ Disjoint s t ∧
        (spanOf Family.size s).gcd (spanOf id t) = d ∧
        ∀ a, Best (s ∪ t) a → Equivalent d v (profile Family.size s d a) := by
  constructor
  · intro hm
    obtain ⟨t,ht,hl,hg,b,hb⟩ := ((property Family.positive hd h).2.2 k v hv).mpr hm
    have hst := far_away hk ht
    refine ⟨t,ht,hl,hst,hg,?_⟩
    rintro a ha
    obtain ⟨c,rfl⟩ := hv
    apply hb _ ⟨a,rfl⟩ a
    rw [← count ht hst hg,← count ht hst hg,Cut.stitch_self]
    exact ha _
  rintro ⟨t,ht,hl,hst,hg,hh⟩
  obtain ⟨a,ha,hs⟩ := retained hd h ht hl hst hg
  exact ⟨_,hs,hh a ha⟩

end
end Frontier.Menu
