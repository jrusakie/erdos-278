import Frontier.Relax.Synthetic

/-! Restore the left records from a generating menu. Only the right
placement supplied by the selected pair is changed. -/
namespace Frontier.Relax
open Finset Relabel Menu Orbit
open scoped Classical
noncomputable section
variable {I : Type*} {n : I → ℕ} {s t : Finset I} {d p q : ℕ}
variable {u v z : Vector} {U W A : Set Vector} {S : Finset Vector}

def repairs (n : I → ℕ) (s t : Finset I) (d : ℕ) (U : Set Vector) (b : I → ℕ) :
    Set Vector :=
  {z | ∃ u ∈ U, ∃ b', Moved n t ((spanOf n t).lcm d) (transfer n s t d) b b' ∧
    z = combine (spanOf n s) (spanOf n t) d u (profile n t (transfer n t s d) b')}

variable [DecidableEq I]

theorem genuine (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : d ∣ spanOf n (s ∪ t)) (hU : U ⊆ universeOf n s (transfer n s t d)) (b : I → ℕ) :
    repairs n s t d U b ⊆ universeOf n (s ∪ t) d := by
  rintro _ ⟨u,hu,b',_,rfl⟩
  obtain ⟨a,rfl⟩ := hU hu
  exact ⟨stitch s a b',splice hn hst hd a b'⟩

theorem repair_trim (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n (s ∪ t))
    (hU : ∀ x ∈ U, Trim (transfer n s t d) x)
    (hu : Trim (transfer n s t d) u) (hp : PriceLe (transfer n s t d) U u) (b : I → ℕ) :
    PriceLe d (repairs n s t d U b)
      (combine (spanOf n s) (spanOf n t) d u (profile n t (transfer n t s d) b)) := by
  intro m T hT
  let q := (spanOf n t).lcm d
  let g := transfer n s t d
  have hq : 0 < q := Nat.lcm_pos (span_pos hn t) (Nat.pos_of_dvd_of_pos hd (span_pos hn _))
  have hg : g ∣ q := Nat.gcd_dvd_right _ _
  obtain ⟨x,hx,b₂,⟨c,ψ,hc⟩,hb⟩ := hp.many hq hg
    (n := withTests n) (t.disjSum ∅) m (fun j => t.disjSum (T j))
    (fun j hj => ext_period n t (hT j hj)) (Sum.elim b Prod.snd)
  let b' := fun i => b₂ (.inl i)
  let φ' := fun j => b₂ (.inr j)
  refine ⟨_,⟨x,hx,b',⟨fun i => c (.inl i),ψ,fun i hi =>
    hc (.inl i) (mem_disjSum.mpr (Or.inl ⟨i,hi,rfl⟩))⟩,rfl⟩,φ',?_⟩
  have hx' : Trim g x := hU x hx
  rw [total hn hd hx' b' φ' m T hT,total hn hd hu b Prod.snd m T hT]
  have he : Sum.elim b' φ' = b₂ := by funext x; cases x <;> rfl
  rw [he]
  exact hb

theorem repair (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n (s ∪ t))
    (hU : U ⊆ universeOf n s (transfer n s t d))
    (hu : Trim (transfer n s t d) u) (hp : PriceLe (transfer n s t d) U u) (b : I → ℕ) :
    PriceLe d (repairs n s t d U b)
      (combine (spanOf n s) (spanOf n t) d u (profile n t (transfer n t s d) b)) := by
  apply repair_trim hn hd _ hu hp b
  intro x hx
  obtain ⟨a,rfl⟩ := hU hx
  exact real_trim hn (Nat.gcd_dvd_left _ _) a

end
end Frontier.Relax
