import Frontier.Balance.Glue

/-! Exposure by a very restricted type of exterior. -/
namespace Frontier.Balance
open Finset
open scoped Classical
noncomputable section
open Orbit Menu
variable {s t : Finset ℕ} {k d : ℕ} {a : Vector}

def ProductMin (t : Finset ℕ) (d : ℕ) (a : Vector) :=
  0 < volume d (profile Family.size t d a) ∧
  ∀ c, volume d (profile Family.size t d a) ≤ volume d (profile Family.size t d c)

theorem product_min (h : Private Family.size t d) (a : Vector) : ProductMin t d a :=
  ⟨regular h a,fun c => ((fixed h a).trans (fixed h c).symm).le⟩

def Match (t s : Finset ℕ) (hd : 0 < d) (a b c : Vector) :=
  ∃ e : Fin d ≃ Fin d, (∀ i, vec t d c (e i) = vec t d a i) ∧
    ∀ p ∈ s, places hd c p = e (places hd b p)

theorem physical (hd : d ∣ spanOf Family.size t) (ha : ProductMin t d a) (k : ℕ) :
    let hp := Nat.pos_of_dvd_of_pos hd (span_pos Family.positive t)
    ∃ (s : Finset ℕ) (b : Vector), Allowed k (spanOf Family.size t) s ∧ s.Nonempty ∧
      Disjoint t (rows d s) ∧
      (spanOf Family.size t).gcd (spanOf Family.size (rows d s)) = d ∧
      Best (t ∪ rows d s) (stitch t a b) ∧
      ∀ c, Best (t ∪ rows d s) c → Match t s hp a b c := by
  let P := spanOf Family.size t
  have hp := Nat.pos_of_dvd_of_pos hd (span_pos Family.positive t)
  let : Nonempty (Fin d) := ⟨⟨0,hp⟩⟩
  have hv (i : Fin d) : 0 < vec t d a i := positive ha.1 (mem_range.mpr i.isLt)
  have hu (u) (h : u ∈ choices t d) : ∀ i, 0 < u i := by
    obtain ⟨c,rfl⟩ := (mem_filter.mp h).2
    exact fun i => positive (ha.1.trans_le (ha.2 c)) (mem_range.mpr i.isLt)
  have hmin (u) (h : u ∈ choices t d) : ∏ i, vec t d a i ≤ ∏ i, u i := by
    obtain ⟨c,rfl⟩ := (mem_filter.mp h).2
    rw [volume_eq,volume_eq]
    exact ha.2 _
  obtain ⟨s,x,h,hn,hwin⟩ := force hv hu hmin (k+P) (span_pos Family.positive t)
  have ht := far_away (Nat.le_add_left P k : P ≤ k+P) (h.far hp)
  have hg := h.shared hd hn
  let b (i : ℕ) := (x (i/d)).val
  have he : places hp b = x := realize hp x
  have hcost (c : Vector) :
      (clear Family.size (t ∪ rows d s) c).card = cost s (vec t d c) (places hp c) := by
    rw [← literal hp h.indep hn ht hg,Cut.stitch_self]
  have hw (c : Vector) (hl : (clear Family.size (t ∪ rows d s) c).card ≤
      (clear Family.size (t ∪ rows d s) (stitch t a b)).card) : Match t s hp a b c := by
    rw [hcost,literal hp h.indep hn ht hg,he] at hl
    unfold Match
    rw [he]
    exact hwin _ (available hp t c) _ hl
  refine ⟨s,b,⟨h.indep,fun p ht => ⟨(Nat.le_add_right k P).trans_lt (h.fresh p ht).1,
    (h.fresh _ ht).2⟩⟩,hn,ht,hg,?_,fun c hc => hw c (hc _)⟩
  intro c
  by_contra! hlt
  obtain ⟨e,he,hf⟩ := hw c hlt.le
  rw [hcost,literal hp h.indep hn ht hg,same e he hf] at hlt
  exact lt_irrefl _ hlt

end
end Frontier.Balance
