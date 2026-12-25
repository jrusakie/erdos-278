import Frontier.Packing.Rows
import Frontier.Selector.Exact

/-! Distinct arbitrarily large moduli suffice for the entire preorder. -/
namespace Frontier.Packing
open Finset
open scoped Classical
noncomputable section
variable {I : Type} {P k D q d m : ℕ} {s g : Finset I} {w : Finset ℕ}
    {n : I → ℕ} {v : Vector} {i : I} {U : Set Vector}

theorem replace [DecidableEq I] (hp : 0 < P) (hq : 0 < q) (hg : P.gcd q = d)
    (hi : i ∉ s) (hm : n i ∣ q) (hs : ∀ j ∈ s, n j ∣ q)
    (h : ∀ D w, Good (P*q) (k+q) D w →
      Answers d U v (join n (n i)) (s.disjSum w) (q*D)) :
    Answers d U v n (insert i s) q := by
  intro f
  let F := rest n s d v f
  obtain ⟨D,w,c,hw,ht,hc⟩ := cover (Nat.mul_pos hp hq) (k+q) (total q F)
  have he := hw.away.of_dvd_left (dvd_mul_left q P)
  have hd : d ∣ q := hg ▸ Nat.gcd_dvd_right _ _
  obtain ⟨b,hb⟩ := upper hq hw.pos he hd hm hs hw.legal v f (f i) hc
  obtain ⟨u,hu,f',hf'⟩ := h D w hw b
  obtain ⟨r,hr⟩ := lower hq hw.pos he hd hm hs hw.legal ht u f'
  have hh := integral hr hf' hb
  refine ⟨u,hu,pin n i (f' ∘ Sum.inl) r,?_⟩
  have hf := single hi n q d v f (f i)
  rw [same] at hf
  rw [single hi,hf]
  exact hh

theorem process (hp : 0 < P) (h : Far P d k U v) (j : ℕ) :
    ∀ (I : Type) (n : I → ℕ) (s g : Finset I) (q : ℕ), 0 < q → P.gcd q = d →
      (∀ i ∈ s, n i ∣ q) → g ⊆ s → s.card ≤ g.card + j →
      Set.InjOn n (↑g) → (∀ i ∈ g, k < n i) → Answers d U v n s q := by
  induction j with
  | zero =>
    intro I n s g q hq hg hs hsub hcard hi hl
    have he := eq_of_subset_of_card_le hsub (by simpa using hcard)
    subst g
    exact h _ _ _ _ hq hg hs hi hl
  | succ j ih =>
    intro I n s g q hq hg hs hsub hcard hi hl
    by_cases he : s ⊆ g
    · have heq := Subset.antisymm he hsub
      subst g
      exact h _ _ _ _ hq hg hs hi hl
    obtain ⟨i,his,hig⟩ := not_subset.mp he
    have hm := hs i his
    have hm' := Nat.pos_of_dvd_of_pos hm hq
    have hs' (z) (hz : z ∈ s.erase i) := hs z (mem_erase.mp hz).2
    have hsub' : g ⊆ s.erase i := subset_erase.mpr ⟨hsub,hig⟩
    rw [← insert_erase his]
    apply replace (k := k) hp hq hg (notMem_erase i s) hm hs'
    intro D w hw
    have he' := hw.away.of_dvd_left (dvd_mul_right P q)
    refine ih _ _ _ (g.disjSum w) _ (Nat.mul_pos hq hw.pos) (period hg he')
      (legal hs' hm hw.legal) (disjSum_mono hsub' Subset.rfl) ?_
      (distinct hq hm' (fun z hz => hs z (hsub hz)) hi
        (fun t ht => (Nat.le_add_left _ _).trans_lt (hw.large t ht)))
      (large hm' hl (fun t ht => (Nat.le_add_right _ _).trans_lt (hw.large t ht)))
    rw [card_disjSum,card_disjSum,card_erase_of_mem his]
    have := card_pos.mpr (show s.Nonempty from ⟨i,his⟩)
    omega

theorem simulate (hp : 0 < P) (h : Far P d k U v) : TailLe P d U v := by
  intro I n s q hq hg hs
  exact process hp h s.card I n s ∅ q hq hg hs (empty_subset _) (by simp) (by simp) (by simp)

theorem all_far (hp : 0 < P) (hd : d ∣ P) :
    Far P d k U v ↔ PriceLe d U v :=
  ⟨fun h => (tails_iff hp hd).mp (simulate hp h),
    fun h I n s q hq hg hs _ _ => h.tail I n s q hq hg hs⟩

theorem arbitrary (hp : 0 < P) (hd : d ∣ P) :
    DistinctTailLe P d U v ↔ PriceLe d U v := by
  refine ⟨fun h => (all_far (k := P) hp hd).mp ?_,fun h => h.tail.distinct⟩
  intro I n s q hq hg hs hi hl
  exact h I n s q hq hg hs hi (fun i gi hu => (hl i gi).not_ge (Nat.le_of_dvd hp hu))

end
end Frontier.Packing
