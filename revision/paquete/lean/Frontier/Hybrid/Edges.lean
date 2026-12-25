import Frontier.Layered.Equal
import Frontier.Compact.Search

/-! Edges touching a shared label and edges local to just one cell.
The high moduli can be much larger than the number of cells. -/
namespace Frontier.Hybrid
open Finset
variable {I : Type*} [LinearOrder I]
variable {n b c : I → ℕ} {d : ℕ} {t : Finset I} {x y : Fin d} {e : I × I}

def anchors (n : I → ℕ) (t : Finset I) (d : ℕ) :=
  t.filter fun i => Glue.lock n t d i ≠ 1

def users (n : I → ℕ) (t : Finset I) (d : ℕ) (b : I → ℕ) (x : Fin d) :=
  slice n t d b x.val

def edges (n : I → ℕ) (t : Finset I) (d : ℕ) (b : I → ℕ) (x : Fin d) :=
  Compact.pairs (rest n d) (users n t d b x)

def shared (n : I → ℕ) (t : Finset I) (d : ℕ) (b : I → ℕ) :=
  (univ.biUnion (edges n t d b)).filter fun e =>
    e.1 ∈ anchors n t d ∨ e.2 ∈ anchors n t d

def privateEdges (n : I → ℕ) (t : Finset I) (d : ℕ) (b : I → ℕ) (x : Fin d) :=
  (edges n t d b x).filter fun e => e.1 ∉ anchors n t d ∧ e.2 ∉ anchors n t d

theorem member (h : e ∈ edges n t d b x) :
    e.1 ∈ users n t d b x ∧ e.2 ∈ users n t d b x ∧
    e.1 < e.2 ∧ 1 < (rest n d e.1).gcd (rest n d e.2) := by
  obtain ⟨hl,hh⟩ := mem_filter.mp h
  exact ⟨(mem_product.mp hl).1,(mem_product.mp hl).2,hh⟩

theorem original (h : e ∈ edges n t d b x) : e ∈ Compact.pairs (rest n d) t := by
  obtain ⟨hi,hj,he⟩ := member h
  exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hj).1⟩,he⟩

theorem local_or_shared (h : e ∈ edges n t d b x) :
    e ∈ shared n t d b ∨ e ∈ privateEdges n t d b x := by
  by_cases hh : e.1 ∈ anchors n t d ∨ e.2 ∈ anchors n t d
  · exact .inl (mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,mem_univ _,h⟩,hh⟩)
  · exact .inr (mem_filter.mpr ⟨h,not_or.mp hh⟩)

theorem repeats (hn : ∀ i, 0 < n i) (hx : e ∈ edges n t d b x)
    (hy : e ∈ edges n t d b y) (hne : x ≠ y) :
    e.1 ∈ anchors n t d ∧ e.2 ∈ anchors n t d := by
  obtain ⟨hi,hj,hl,hg⟩ := member hx
  obtain ⟨hi',hj',_⟩ := member hy
  obtain ⟨hi,hu⟩ := mem_filter.mp hi
  obtain ⟨hj,hv⟩ := mem_filter.mp hj
  have hh : ¬d ∣ Nat.lcm (n e.1) (n e.2) := by
    intro hd
    have hc := Nat.mod_lcm (hu.trans (mem_filter.mp hi').2.symm)
      (hv.trans (mem_filter.mp hj').2.symm)
    exact hne (Fin.ext ((hc.of_dvd (recover_dvd (hn _) (hn _) hd)).eq_of_lt_of_lt x.isLt y.isLt))
  refine ⟨mem_filter.mpr ⟨hi,?_⟩,mem_filter.mpr ⟨hj,?_⟩⟩
  · intro he
    exact hg.ne' (Nat.eq_one_of_dvd_one (Glue.lock_dvd.mp (dvd_of_eq he) _ hj hl.ne hh))
  · intro he
    rw [Nat.lcm_comm] at hh
    rw [Nat.gcd_comm] at hg
    exact hg.ne' (Nat.eq_one_of_dvd_one (Glue.lock_dvd.mp (dvd_of_eq he) _ hi hl.ne.symm hh))

theorem shared_disjoint (n : I → ℕ) (t : Finset I) (d : ℕ) (b : I → ℕ) (x : Fin d) :
    Disjoint (shared n t d b) (privateEdges n t d b x) :=
  disjoint_left.mpr fun _ hl hr => (not_or.mpr (mem_filter.mp hr).2) (mem_filter.mp hl).2

theorem edge_bound (n : I → ℕ) (t : Finset I) (d : ℕ) (b : I → ℕ) (x : Fin d) :
    (shared n t d b).card + (privateEdges n t d b x).card ≤ (Compact.pairs (rest n d) t).card := by
  rw [← card_union_of_disjoint (shared_disjoint n t d b x)]
  apply card_le_card
  intro e he
  rcases mem_union.mp he with h|h
  · obtain ⟨y,_,hh⟩ := mem_biUnion.mp (mem_filter.mp h).1
    exact original hh
  · exact original (mem_filter.mp h).1

end Frontier.Hybrid
