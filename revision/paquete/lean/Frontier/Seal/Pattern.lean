import Frontier.Seal.Read
import Frontier.Orbit.Action

/-! A prescribed initial pattern extends to a pattern characterizing
*all* optima, with no interaction of the high factors. -/
namespace Frontier.Seal
open Finset Orbit Menu
open scoped Classical
noncomputable section
variable {s t u : Finset ℕ} {a b c : Vector} {d k : ℕ}

theorem optimal (hs : Private Family.size s d) (ha : Best s a)
    (hh : Same (low d) s a b) : Best s b := by
  obtain ⟨f,hf,he⟩ := (motion_iff hs.dpos).mp ((match_iff hs).mpr hh)
  have heq : (clear Family.size s a).card = (clear Family.size s b).card := by
    rw [clear_size,clear_size,profile_total hs.dpos,profile_total hs.dpos]
    refine sum_bij (fun i _ => f i) (fun _ hx => hf.perm.mapsTo hx)
      (fun _ hx _ hy h => hf.perm.injOn hx hy h) ?_ ?_
    · intro i hi
      obtain ⟨j,hj,h⟩ := hf.perm.surjOn hi
      exact ⟨j,hj,h⟩
    exact fun i hi => (he _ (mem_range.mp hi)).symm
  exact fun c => heq.symm.trans_le (ha c)

theorem marked (hs : Private Family.size s d) (hm : Marked s d a) (k : ℕ) :
    ∃ t b, Extra s t d k ∧ (∀ i ∈ s, b i = a i) ∧ Best (s ∪ t) b ∧
      ∀ c, Best (s ∪ t) c ↔ Same (low d) (s ∪ t) b c := by
  obtain ⟨t,b,ht,hn,hd,_,hb,he⟩ := Balance.physical hs.divides (Balance.product_min hs a) k
  have hh := product_rows ht hs.dpos hn hd
  refine ⟨Balance.rows d t,stitch s a b,hh,fun i hi => ite_eq_left hi,hb,?_⟩
  intro c
  exact ⟨fun hc => read hs hm ht.indep hd (he c hc),optimal (hh.merge hs) hb⟩

theorem extend (hs : Private Family.size s d) (a : Vector) (k : ℕ) :
    ∃ t b, Extra s t d k ∧ (∀ i ∈ s, b i = a i) ∧ Best (s ∪ t) b ∧
      ∀ c, Best (s ∪ t) c ↔ Same (low d) (s ∪ t) b c := by
  obtain ⟨u,b,hu,hm,hb⟩ := markers hs a k
  obtain ⟨t,c,ht,hc,hg,he⟩ := marked (hu.merge hs) hm k
  rw [union_assoc] at hg he
  exact ⟨u ∪ t,c,hu.chain ht,fun i hi => (hc i (mem_union_left _ hi)).trans (hb i hi),hg,he⟩

end
end Frontier.Seal
