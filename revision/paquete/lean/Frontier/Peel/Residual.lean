import Frontier.Peel.Charge
import Frontier.Peel.Division

/-! What is still unresolved after one column. Once an edge
has disappeared it can never be reintroduced by later digits. -/
namespace Frontier.Peel
open Finset
open scoped Classical
noncomputable section

variable {I : Type*}

def remain (G : Edges I) (n : I → ℕ) (d : ℕ) (a : I → ℕ) :=
  G.filter fun e => a e.1 ≡ a e.2 [MOD ((n e.1).gcd (n e.2)).gcd d]

def active (G : Edges I) (n : I → ℕ) (p : ℕ) :=
  G.filter fun e => p ∣ (n e.1).gcd (n e.2)

variable {G : Edges I} {p d : ℕ} {a b n : I → ℕ} {i j : I}

theorem mem_remain : (i,j) ∈ remain G n d a ↔
    (i,j) ∈ G ∧ a i ≡ a j [MOD ((n i).gcd (n j)).gcd d] := mem_filter

theorem simpler (hG : Simple G) (n : I → ℕ) (d : ℕ) (a : I → ℕ) :
    Simple (remain G n d a) := by
  intro i j h
  obtain ⟨hm,he⟩ := mem_remain.mp h
  exact ⟨(hG i j hm).1,mem_remain.mpr ⟨(hG i j hm).2,by rw [Nat.gcd_comm (n j)]; exact he.symm⟩⟩

theorem active_simple (hG : Simple G) (n : I → ℕ) (p : ℕ) : Simple (active G n p) := by
  intro i j h
  have hm := mem_filter.mp h
  exact ⟨(hG i j hm.1).1,mem_filter.mpr ⟨(hG i j hm.1).2,
    by change p ∣ (n j).gcd (n i); rw [Nat.gcd_comm]; exact hm.2⟩⟩

theorem remain_digit (hp : p.Prime) (ha : Bounded p a) (n : I → ℕ) (G : Edges I) :
    remain G n p a = G \ separated (active G n p) a := by
  ext ⟨i,j⟩
  rw [mem_remain,mem_sdiff,mem_sep,active,mem_filter]
  change _ ↔ (i,j) ∈ G ∧ ¬ (((i,j) ∈ G ∧ p ∣ (n i).gcd (n j)) ∧ a i ≠ a j)
  by_cases hd : p ∣ (n i).gcd (n j)
  · rw [Nat.gcd_eq_right hd]
    have he : a i ≡ a j [MOD p] ↔ a i = a j :=
      ⟨fun h => h.eq_of_lt_of_lt (ha i) (ha j),fun h => h ▸ Nat.ModEq.refl _⟩
    rw [he]; tauto
  · rw [((hp.coprime_iff_not_dvd.mpr hd).symm).gcd_eq_one]
    exact ⟨fun h => ⟨h.1,fun k => hd k.1.2⟩,fun h => ⟨h.1,Nat.modEq_one⟩⟩

variable [Fintype I]

theorem digit_cover (hG : Simple G) (hp : p.Prime) (n : I → ℕ) (ha : Bounded p a) :
    ∃ b ∈ choices (active G n p) p, remain G n p b ⊆ remain G n p a := by
  have hs := active_simple hG n p
  obtain ⟨b,hb,he⟩ := choices_cover hs hp.pos ha
  refine ⟨b,hb,?_⟩
  rw [remain_digit hp ha,remain_digit hp (choices_mem hs hp.pos hb)]
  exact fun _ h => mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun hc => (mem_sdiff.mp h).2 (he hc)⟩

theorem spent (hG : Simple G) (hp : p.Prime) (ha : a ∈ choices (active G n p) p) :
    (p-1) * (heavy (active G n p) p).card + (remain G n p a).card ≤ G.card := by
  rw [remain_digit hp (choices_mem (active_simple hG _ _) hp.pos ha)]
  have he : separated (active G n p) a ⊆ G :=
    fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have hh := payment ha
  rw [add_comm]
  exact (Nat.add_le_add_left hh _).trans_eq (card_sdiff_add_card_eq_card he)

end
end Frontier.Peel
