import Frontier.Masked

/-!
When *both* menus have been pruned assuming free exterior residues, the
two representatives need not work together. A single shared repaint on
the first side, followed by ordinary gluing, is enough at every node.
-/
namespace Frontier
open Finset
open scoped Classical
noncomputable section
variable {I : Type*} [DecidableEq I] {n : I → ℕ} {s t : Finset I} {d : ℕ}

def transfer (n : I → ℕ) (s t : Finset I) (d : ℕ) :=
  (spanOf n s).gcd ((spanOf n t).lcm d)

def Supports (n : I → ℕ) (s : Finset I) (d : ℕ) (U : Set (I → ℕ)) :=
  ∀ a : I → ℕ, PriceLe d (profile n s d '' U) (profile n s d a)

variable {U W : Set (I → ℕ)}

omit [DecidableEq I] in
theorem Supports.full (n : I → ℕ) (s : Finset I) (d : ℕ) :
    Supports n s d Set.univ :=
  fun a => PriceLe.refl ⟨a,Set.mem_univ _,rfl⟩

omit [DecidableEq I] in
theorem Supports.prune (h : Supports n s d U)
    (k : ∀ a ∈ U, PriceLe d (profile n s d '' W) (profile n s d a)) :
    Supports n s d W := by
  intro b
  apply (h b).trans
  rintro _ ⟨a,ha,rfl⟩
  exact k a ha

omit [DecidableEq I] in
theorem Supports.root (h : Supports n s 1 U) (b : I → ℕ) :
    ∃ a ∈ U, profile n s 1 a 0 ≤ profile n s 1 b 0 := by
  obtain ⟨_,⟨a,ha,rfl⟩,he⟩ := (h b).scalar
  exact ⟨a,ha,he⟩

theorem shift_left (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : d ∣ spanOf n (s ∪ t)) (a b : I → ℕ) (φ : Ink)
    (m : ℕ) (T : ℕ → Test) (hT : ∀ z < m, Legal d (T z))
    (h : Supports n s (transfer n s t d) U) :
    ∃ a' ∈ U, ∃ (b' : I → ℕ) (φ' : Ink),
      Moved n t ((spanOf n t).lcm d) (transfer n s t d) b b' ∧
      invoice d (profile n (s ∪ t) d (stitch s a' b')) φ' m T ≤
      invoice d (profile n (s ∪ t) d (stitch s a b)) φ m T := by
  let q := (spanOf n t).lcm d
  let g := transfer n s t d
  have hq : 0 < q := Nat.lcm_pos (span_pos hn t) (Nat.pos_of_dvd_of_pos hd (span_pos hn _))
  have hg : g ∣ q := Nat.gcd_dvd_right _ _
  obtain ⟨_,⟨a',ha',rfl⟩,b₂,⟨c,ψ,hc⟩,hb⟩ := (h a).many hq hg
    (n := withTests n) (t.disjSum ∅) m (fun j => t.disjSum (T j))
    (fun j hj => ext_period n t (hT j hj)) (Sum.elim b φ)
  let b' := fun i => b₂ (.inl i)
  let φ' := fun j => b₂ (.inr j)
  refine ⟨a',ha',b',φ',⟨fun i => c (.inl i),ψ,fun i hi =>
    hc (.inl i) (mem_disjSum.mpr (Or.inl ⟨i,hi,rfl⟩))⟩,?_⟩
  rw [split_invoice hn hst hd a' b' φ' m T hT, split_invoice hn hst hd a b φ m T hT]
  have he : Sum.elim b' φ' = b₂ := by funext x; cases x <;> rfl
  rw [he]
  exact hb

theorem reverse_stitch (hst : Disjoint s t) (a b : I → ℕ) (n : I → ℕ) (d : ℕ) :
    profile n (s ∪ t) d (stitch s a b) = profile n (t ∪ s) d (stitch t b a) := by
  rw [union_comm]
  apply agree
  intro i hi
  rcases mem_union.mp hi with ht | hs
  · simp [stitch, ht, show i ∉ s by exact fun hs => disjoint_left.mp hst hs ht]
  · simp [stitch, hs, show i ∉ t by exact fun ht => disjoint_left.mp hst hs ht]

/-- First choose from U, then from W. Store the changed labels explicitly. -/
def joint (n : I → ℕ) (s t : Finset I) (d : ℕ) (U W : Set (I → ℕ)) : Set (I → ℕ) :=
  {z | ∃ a ∈ U, ∃ b ∈ W, ∃ a', Moved n s ((spanOf n s).lcm d) (transfer n t s d) a a' ∧
    z = stitch s a' b}

theorem Supports.join (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : d ∣ spanOf n (s ∪ t))
    (hl : Supports n s (transfer n s t d) U)
    (hr : Supports n t (transfer n t s d) W) :
    Supports n (s ∪ t) d (joint n s t d U W) := by
  intro b m T hT
  obtain ⟨a,ha,c,φ,_,h₁⟩ := shift_left hn hst hd b b Prod.snd m T hT hl
  obtain ⟨b',hb',a',ψ,hm,h₂⟩ := shift_left hn hst.symm
    (show d ∣ spanOf n (t ∪ s) by rwa [union_comm]) c a φ m T hT hr
  refine ⟨_,⟨stitch s a' b',⟨a,ha,b',hb',a',hm,rfl⟩,rfl⟩,ψ,?_⟩
  have hb : stitch s b b = b := by funext i; simp [stitch]
  rw [hb, reverse_stitch hst a c] at h₁
  rw [reverse_stitch hst a' b']
  exact h₂.trans h₁

end
end Frontier
