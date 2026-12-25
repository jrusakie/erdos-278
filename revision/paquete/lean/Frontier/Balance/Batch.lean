import Frontier.Balance.Loaded

/-! Simultaneous choice of a full batch. -/
namespace Frontier.Balance
open Finset
open scoped Classical
noncomputable section
open Reserve
variable {J : Type} [Fintype J] {C : Chart J} {R : ℕ → Prop} {k N B : ℕ}
variable {X S T η : ℝ} {r : J → ℝ} {s : Finset ℕ}

theorem Room.batch (h : Room C R k η X) (hk : 1 ≤ k) (hs : 0 < S) (hx : X ≤ 1/S)
    (ht : Next C S T) (hr : Shape C S r) (hn : Loaded R k B N s)
    (hb : Paid J S N) (I : Finset J) :
    ∃ (a : J → ℕ) (L : ℕ), Loaded R k B L (s ∪ I.image a) ∧ Spent J S I.card L ∧
      Set.InjOn a I ∧ (∀ i ∈ I, a i ∉ s ∧ Hit C T r i (a i)) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,N,by simpa using hn,by simpa [Spent,Paid] using hb,by simp,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨a,L,hl,hh,hin,hw⟩ := ih
    obtain ⟨q,hq,hk',hu,he⟩ := h.row hs hx ht hr hl.pos
      (hh.valid (card_le_univ I) (h.base.trans hx)) i
    let b (j : J) := if j = i then q else a j
    have hc (j) (hj : j ∈ I) : b j = a j :=
      ite_eq_right (by rintro rfl; contradiction)
    have h₀ : b i = q := ite_eq_left rfl
    have hf : q ∉ s ∪ I.image a := hl.new hq
    have hne (j) (hj : j ∈ I) : q ≠ a j := fun eq =>
      hf (mem_union_right _ (mem_image.mpr ⟨j,hj,eq.symm⟩))
    refine ⟨b,L*q,?_,?_,?_,?_⟩
    · rw [image_insert,h₀,image_congr hc,union_insert]
      exact hl.add hk hq hk'
    · rw [card_insert_of_notMem hi]
      exact hh.add hl.pos (by omega) hu
    · intro u hu v hv eq
      rcases mem_insert.mp hu with hu'|hu' <;> rcases mem_insert.mp hv with hv'|hv'
      · exact hu'.trans hv'.symm
      · rw [hu',h₀,hc v hv'] at eq
        exact (hne _ hv' eq).elim
      · rw [hv',h₀,hc u hu'] at eq
        exact (hne _ hu' eq.symm).elim
      rw [hc _ hu',hc _ hv'] at eq
      exact hin hu' hv' eq
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · rw [h₀]
      exact ⟨fun hm => hf (mem_union_left _ hm),he⟩
    rw [hc _ hj]
    exact hw j hj

theorem Room.full (h : Room C R k η X) (hk : 1 ≤ k) (hs : 0 < S) (hx : X ≤ 1/S)
    (ht : Next C S T) (hr : Shape C S r) (hn : Loaded R k B N s)
    (hb : Paid J S N) :
    ∃ (a : J → ℕ) (L : ℕ), Loaded R k B L (s ∪ univ.image a) ∧ Paid J T L ∧
      Function.Injective a ∧ (∀ i, a i ∉ s) ∧ Shape C T (fun i => r i - Forcing.w (a i)) := by
  obtain ⟨a,L,hl,hh,hi,hw⟩ := h.batch hk hs hx ht hr hn hb univ
  rw [card_univ] at hh
  exact ⟨a,L,hl,hh.next hs (h.base.trans hx) ht,fun _ _ => hi (mem_univ _) (mem_univ _),
    fun i => (hw i (mem_univ i)).1,fun i => (hw i (mem_univ i)).2⟩

end
end Frontier.Balance
