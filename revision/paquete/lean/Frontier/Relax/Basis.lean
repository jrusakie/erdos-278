import Frontier.Relax.Merge

/-! Any irredundant result of the numerical step is a basis of
actual profiles. There is a local recovery rule following one
chosen right witness and then one chosen left witness. -/
namespace Frontier.Relax
open Finset Relabel Menu Orbit
open scoped Classical
noncomputable section
variable {I : Type*} {n : I → ℕ} {s t : Finset I} {d p q : ℕ}
variable {u v z : Vector} {U W A : Set Vector} {S : Finset Vector}
variable {L R : Finset Vector}

theorem reduce (d : ℕ) (A : Finset Vector) : ∃ S, Basis d (↑A) S := by
  obtain ⟨S,hS,hg,hi⟩ := Menu.reduce (d := d) (S := A) (A := ↑A) (fun _ hz => PriceLe.refl hz)
  exact ⟨S,hS,hg,hi⟩

theorem trimmed (hd : 0 < d) (hz : z ∈ merge p q d L R) : Trim d z := by
  obtain ⟨_,_,_,_,rfl⟩ := mem_merge.mp hz
  exact fun _ hx => project_out hd hx _

variable [DecidableEq I]

theorem basis (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : d ∣ spanOf n (s ∪ t))
    (hl : Basis (transfer n s t d) (universeOf n s (transfer n s t d)) L)
    (hr : Basis (transfer n t s d) (universeOf n t (transfer n t s d)) R)
    (hs : Basis d (↑(merge (spanOf n s) (spanOf n t) d L R)) S) :
    Basis d (universeOf n (s ∪ t) d) S := by
  have hg : Generates d (↑S) (universeOf n (s ∪ t) d) :=
    fun z hz => (covers hn hst hd hl hr z hz).trans hs.2.1
  refine ⟨?_,hg,hs.2.2⟩
  intro z hz
  apply recognize hn hd hg (hs.2.2 z hz)
  · exact trimmed (Nat.pos_of_dvd_of_pos hd (span_pos hn _)) (hs.1 hz)
  exact replaceable hn hst hd hl hr z (hs.1 hz)

theorem restore (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : d ∣ spanOf n (s ∪ t))
    (hl : Basis (transfer n s t d) (universeOf n s (transfer n s t d)) L)
    (hr : Basis (transfer n t s d) (universeOf n t (transfer n t s d)) R)
    (hs : Basis d (↑(merge (spanOf n s) (spanOf n t) d L R)) S) (hz : z ∈ S)
    (hu : u ∈ relax (spanOf n s) (transfer n s t d) (↑L))
    (b : I → ℕ)
    (he : z = combine (spanOf n s) (spanOf n t) d u (profile n t (transfer n t s d) b)) :
    ∃ x ∈ L, ∃ b', Moved n t ((spanOf n t).lcm d) (transfer n s t d) b b' ∧
      Equivalent d z (combine (spanOf n s) (spanOf n t) d x (profile n t (transfer n t s d) b')) := by
  have he' : transfer n s t d ∣ spanOf n s := Nat.gcd_dvd_left _ _
  have hp := Nat.pos_of_dvd_of_pos he' (span_pos hn s)
  obtain ⟨hc,hi⟩ := (rule hp (boxed hn he' hl.1)).mp hu
  have ht := repair hn hd hl.1 (mem_box.mp hc).1 hi b
  rw [← he] at ht
  obtain ⟨_,⟨x,hx,b',hm,rfl⟩,ha⟩ := retrieve hn hd (basis hn hst hd hl hr hs).2.1
    (hs.2.2 _ hz) (genuine hn hst hd hl.1 b) ht
  exact ⟨x,hx,b',hm,ha⟩

theorem recovery (hn : ∀ i, 0 < n i) (hst : Disjoint s t)
    (hd : d ∣ spanOf n (s ∪ t))
    (hl : Basis (transfer n s t d) (universeOf n s (transfer n s t d)) L)
    (hr : Basis (transfer n t s d) (universeOf n t (transfer n t s d)) R)
    (hs : Basis d (↑(merge (spanOf n s) (spanOf n t) d L R)) S) (hz : z ∈ S) :
    ∃ v ∈ R, ∀ b : I → ℕ, profile n t (transfer n t s d) b = v →
      ∃ x ∈ L, ∃ b', Moved n t ((spanOf n t).lcm d) (transfer n s t d) b b' ∧
        ∃ f, Motion d f ∧ ∀ a : I → ℕ, profile n s (transfer n s t d) a = x →
          ∀ j < d, profile n (s ∪ t) d (stitch s a b') (f j) = z j := by
  obtain ⟨u,hu,v,hv,he⟩ := mem_merge.mp (hs.1 hz)
  refine ⟨v,hv,?_⟩
  intro b hb
  rw [← hb] at he
  obtain ⟨x,hx,b',hm,h⟩ := restore hn hst hd hl hr hs hz hu b he
  obtain ⟨f,hf,hg⟩ := (motion_iff (Nat.pos_of_dvd_of_pos hd (span_pos hn _))).mp h
  refine ⟨x,hx,b',hm,f,hf,?_⟩
  intro a ha j hj
  rw [splice hn hst hd,ha]
  exact hg j hj

end
end Frontier.Relax
