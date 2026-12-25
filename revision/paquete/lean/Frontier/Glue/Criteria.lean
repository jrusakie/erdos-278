import Frontier.Glue.Rows

/-! Exact profiles and upper targets by gluing translated local
solutions. In the first test all active rows must be used. -/
namespace Frontier.Glue
open Finset
open scoped Classical
noncomputable section

variable {V : Type*}
variable {r n : V → ℕ} {t : Finset V} {d : ℕ} {U : ℕ → Finset V} {C : ℕ → V → ℕ}

def Levels (n : V → ℕ) (t : Finset V) (d : ℕ) (v : Vector) :=
  ∃ (b : V → ℕ) (C : ℕ → V → ℕ),
    Balanced (board (rest n d) d (slice n t d b) C) ∧
    ∀ x < d, Cut.gap (rest n d) t (slice n t d b x) (C x) = v x

def Tickets (n : V → ℕ) (t : Finset V) (d : ℕ) (v : Vector) :=
  ∃ (U : ℕ → Finset V) (C : ℕ → V → ℕ),
    Cut.Compatible n d U ∧ Balanced (board (rest n d) d U C) ∧
    ∀ x < d, U x ⊆ t ∧ Cut.gap (rest n d) t (U x) (C x) ≤ v x

theorem agree (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n t) (b : V → ℕ)
    (h : Balanced (board (rest n d) d (slice n t d b) C)) :
    ∃ c, ∀ x < d, profile n t d (Cut.labels n t d b c) x =
      Cut.gap (rest n d) t (slice n t d b x) (C x) := by
  have ht : ∀ x < d, slice n t d b x ⊆ t := fun _ _ => filter_subset _ _
  obtain ⟨c,hc⟩ := single_source (Cut.positive hn d) ht h
  exact ⟨c,fun x hx => (Cut.cell hn hd b c hx).trans (hc x hx)⟩

theorem levels_iff (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n t) (v : Vector) :
    (∃ a, ∀ x < d, profile n t d a x = v x) ↔ Levels n t d v := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,c,hc⟩ := Cut.split hn hd a
    have ht : ∀ x < d, slice n t d b x ⊆ t := fun _ _ => filter_subset _ _
    exact ⟨b,fun _ => c,constant (Cut.positive hn d) ht c,fun x hx => (hc x hx).symm.trans (ha x hx)⟩
  · rintro ⟨b,C,hb,hc⟩
    obtain ⟨c,h⟩ := agree hn hd b hb
    exact ⟨_,fun x hx => (h x hx).trans (hc x hx)⟩

theorem tickets_iff (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n t) (v : Vector) :
    (∃ a, Below d (profile n t d a) v) ↔ Tickets n t d v := by
  rw [Cut.demands_iff hn hd]
  constructor
  · rintro ⟨b,U,hu,h⟩
    exact ⟨U,fun _ => b,hu,constant (Cut.positive hn d) (fun x hx => (h x hx).1) b,h⟩
  · rintro ⟨U,C,hu,hb,h⟩
    obtain ⟨b,hh⟩ := single_source (Cut.positive hn d) (fun x hx => (h x hx).1) hb
    exact ⟨b,U,hu,fun x hx => ⟨(h x hx).1,(hh x hx).trans_le (h x hx).2⟩⟩

end
end Frontier.Glue
