import Frontier.Six.Loss
import Frontier.Conflict.Blocker

/-! A bottleneck certificate for arbitrary inputs. D is an lcm
threshold. Every assignment meets some demanded pair at cost at
least 1/D iff all the demands in some obstruction have lcm at most D. -/
namespace Frontier.Six
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {m : ℕ} {n a b x y : I → ℕ}
variable {S T U V : Finset I} {i j u v : I} {B : Finset (Finset I)} {C : List (I → ℕ)}
open Conflict Peel
variable {D : ℕ}

def inevitable (n : I → ℕ) (D : ℕ) :=
  ∀ a, ∃ i j, i ≠ j ∧ Meets n a i j ∧ pair n i j ≤ D

def cheap (n : I → ℕ) (D : ℕ) :=
  (univ : Finset I).offDiag.filter fun e => pair n e.1 e.2 ≤ D

def hits (n : I → ℕ) (i j : I) :=
  ∀ C ⊆ (univ : Finset I).offDiag, Circuit n C → (i,j) ∈ C ∨ (j,i) ∈ C

theorem inevitable_iff : inevitable n D ↔ ∃ C ⊆ cheap n D, Circuit n C := by
  constructor
  · intro h
    apply circuit
    rintro ⟨a,ha⟩
    obtain ⟨i,j,he,hm,hc⟩ := h a
    exact ha (i,j) (mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_univ _,mem_univ _,he⟩,hc⟩)
      ((mem_graph _ _ _ _).mpr hm)
  rintro ⟨C,hC,hc⟩ a
  by_contra ht
  apply hc.1
  refine ⟨a,?_⟩
  rintro ⟨i,j⟩ he hm
  obtain ⟨hu,hv⟩ := mem_filter.mp (hC he)
  exact ht ⟨i,j,(mem_offDiag.mp hu).2.2,(mem_graph _ _ _ _).mp hm,hv⟩

theorem hits_all : (∃ a, Only n a i j) ↔ hits n i j := by
  have hh (a) : Only n a i j ↔
      outcome n univ.offDiag a ⊆ {(i,j),(j,i)} := by
    constructor
    · rintro h ⟨u,v⟩ he
      obtain ⟨hp,hq⟩ := mem_outcome.mp he
      rcases h u v (mem_offDiag.mp hp).2.2 ((mem_graph _ _ _ _).mp hq) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact mem_insert_self _ _
      exact mem_insert_of_mem (mem_singleton_self _)
    intro h u v he hm
    have hu : (u,v) ∈ outcome n univ.offDiag a := mem_outcome.mpr
      ⟨mem_offDiag.mpr ⟨mem_univ _,mem_univ _,he⟩,(mem_graph _ _ _ _).mpr hm⟩
    simpa only [mem_insert,mem_singleton,Prod.mk.injEq] using h hu
  simp only [hh]
  rw [hits_iff]
  constructor
  · intro h C hC hc
    obtain ⟨e,he,hg⟩ := h C hC hc
    rcases mem_insert.mp hg with rfl|hk
    · exact Or.inl he
    exact Or.inr ((mem_singleton.mp hk) ▸ he)
  intro h C hC hc
  rcases h C hC hc with he|he
  · exact ⟨_,he,mem_insert_self _ _⟩
  exact ⟨_,he,mem_insert_of_mem (mem_singleton_self _)⟩

theorem paid (hn : ∀ i, 0 < n i) (h : inevitable n D) (a : I → ℕ) :
    fraction n a univ ≤ Six.cap n D ∧ (fraction n a univ = Six.cap n D ↔
      ∃ i j, i ≠ j ∧ pair n i j = D ∧ Only n a i j) := by
  obtain ⟨i,j,he,hm,hu⟩ := h a
  obtain ⟨hl,hh⟩ := meeting hn he hm
  have hp : 0 < pair n i j := Nat.lcm_pos (hn _) (hn _)
  have hc := cap_le hp hu n
  refine ⟨hl.trans hc,?_,?_⟩
  · intro ha
    have ht : pair n i j = D := hu.eq_or_lt.resolve_right
      (fun hv => (hl.trans_lt (cap_lt hp hv n)).ne ha)
    exact ⟨i,j,he,ht,hh.mp (ha.trans (congrArg (Six.cap n) ht).symm)⟩
  rintro ⟨u,v,hv,hd,ho⟩
  have hg : Meets n a u v := by
    rcases ho _ _ he hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hm
    rw [Meets,Nat.gcd_comm]
    exact Nat.ModEq.symm hm
  exact ((meeting hn hv hg).2.mpr ho).trans (congrArg (Six.cap n) hd)

theorem attainable (hn : ∀ i, 0 < n i) (h : inevitable n D) :
    (∃ a, fraction n a univ = Six.cap n D) ↔
      ∃ i j, i ≠ j ∧ pair n i j = D ∧ hits n i j := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨i,j,he,hp,ho⟩ := (paid hn h a).2.mp ha
    exact ⟨i,j,he,hp,hits_all.mp ⟨a,ho⟩⟩
  rintro ⟨i,j,he,hp,hh⟩
  obtain ⟨a,ho⟩ := hits_all.mpr hh
  exact ⟨a,(paid hn h a).2.mpr ⟨i,j,he,hp,ho⟩⟩

end
end Frontier.Six
