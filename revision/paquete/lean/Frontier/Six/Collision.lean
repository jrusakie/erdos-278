import Frontier.Six.Shape

/-! Any m+1 rows on one parity force a meeting. If only one
particular pair is allowed to meet, its endpoints must be there. -/
namespace Frontier.Six
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {m : ℕ} {n a b x y : I → ℕ}
variable {S T U V : Finset I} {i j u v : I} {B : Finset (Finset I)} {C : List (I → ℕ)}

def Meets (n a : I → ℕ) (i j : I) := a i ≡ a j [MOD (n i).gcd (n j)]

def Only (n a : I → ℕ) (i j : I) :=
  ∀ u v, u ≠ v → Meets n a u v → (u=i ∧ v=j) ∨ (u=j ∧ v=i)

theorem forced (h : Shape m n) (ha : Conflict.Fits n 2 x a)
    (hs : S ⊆ major m x) (hc : m < S.card) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ Meets n a i j := by
  let f (i) := (a i % (2*m)) / 2
  have hp := h.positive
  have hf (i) : f i < m := by
    have := Nat.mod_lt (a i) (by omega : 0 < 2*m)
    unfold f
    omega
  obtain ⟨i,hi,j,hj,hij,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by rwa [card_range] : (range m).card < S.card) (fun i _ => mem_range.mpr (hf i))
  refine ⟨i,hi,j,hj,hij,?_⟩
  have hm := (same_side m x i j).mpr (iff_of_true (hs hi) (hs hj))
  have hh := (fits h |>.mp ha i).trans (hm.trans (fits h |>.mp ha j).symm)
  have he' : (a i % (2*m)) % 2 = (a j % (2*m)) % 2 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]
    exact hh
  rw [Meets,h.common i j hij,Nat.ModEq]
  unfold f at he
  omega

theorem unavoidable (h : Shape m n) (a : I → ℕ) : ∃ i j, i ≠ j ∧ Meets n a i j := by
  obtain ⟨i,_,j,_,he⟩ := forced h (x:=a) (a:=a) (fun _ => Nat.ModEq.refl _)
    Subset.rfl (big h a)
  exact ⟨i,j,he⟩

theorem unique_side (h : Shape m n) (ha : Conflict.Fits n 2 x a) (ho : Only n a i j) :
    (major m x).card = m+1 ∧ i ∈ major m x ∧ j ∈ major m x := by
  have hh := big h x
  have hl (S) (hs : S ⊆ major m x) (hc : m < S.card) : i ∈ S ∧ j ∈ S := by
    obtain ⟨u,hu,v,hv,he,hf⟩ := forced h ha hs hc
    rcases ho u v he hf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hu,hv⟩
    exact ⟨hv,hu⟩
  have hm := hl _ Subset.rfl hh
  refine ⟨?_,hm⟩
  have he := card_erase_add_one hm.1
  by_contra ht
  exact notMem_erase i _ (hl _ (erase_subset i _) (by omega)).1

omit [Fintype I] in
theorem nested (ho : Only n a i j) (hm : Meets n b i j) (s : Finset I) :
    Compact.Nested n s a b := by
  intro u _ v _ h
  by_cases hv : u = v
  · subst v; exact Nat.ModEq.refl _
  rcases ho u v hv h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hm
  rw [Nat.gcd_comm]
  exact Nat.ModEq.symm hm

end
end Frontier.Six
