import Frontier.Paths.Join

/-! One more pin. For all congruences demanded at that vertex,
compatibility at the pairwise gcd follows by joining paths. -/
namespace Frontier.Paths
open Finset Peel Conflict
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c x y : I → ℕ} {S T U V W : Finset I}
variable {E F H K : Edges I} {i j k u v : I} {d e f : ℕ}

def Fixed (S : Finset I) (a x : I → ℕ) := ∀ i ∈ S, x i = a i

def Coherent (n : I → ℕ) (E : Edges I) (S U : Finset I) (a : I → ℕ) :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ d, Link n E U d i j → a i ≡ a j [MOD d]

theorem Coherent.pin (hn : ∀ i, 0 < n i) (h : Coherent n E S U a)
    (hu : u ∈ U) (hs : u ∉ S) :
    ∃ z, ∀ i ∈ S, ∀ d, Link n E U d u i → z ≡ a i [MOD d] := by
  let R := (S ×ˢ range (n u+1)).filter fun e => Link n E U e.2 u e.1
  let m (e : I × ℕ) := max 1 e.2
  have hh (e) (he : e ∈ R) : e.1 ∈ S ∧ Link n E U (m e) u e.1 := by
    obtain ⟨hl,hr⟩ := mem_filter.mp he
    have hi := (mem_product.mp hl).1
    have hd := (hr.divides (fun h => hs (h.symm ▸ hi))).1
    exact ⟨hi,by rwa [show m e = e.2 from max_eq_right (Nat.pos_of_dvd_of_pos hd (hn u))]⟩
  have hc : ∀ e ∈ R, ∀ f ∈ R, a e.1 ≡ a f.1 [MOD (m e).gcd (m f)] := by
    intro e he f hf
    obtain ⟨hi,hl⟩ := hh _ he
    obtain ⟨hj,hr⟩ := hh _ hf
    exact h _ hi _ hj _ ((hl.reverse.lower (Nat.gcd_dvd_left _ _)).through hu
      (hr.lower (Nat.gcd_dvd_right _ _)))
  obtain ⟨z,hz⟩ := Compact.simultaneous (n:=m) (b:=fun e => a e.1)
    (fun _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) hc
  refine ⟨z,?_⟩
  intro i hi d hd
  have he := (hd.divides (fun h => hs (h.symm ▸ hi))).1
  have hr : (i,d) ∈ R := mem_filter.mpr ⟨mem_product.mpr ⟨hi,
    mem_range_succ_iff.mpr (Nat.le_of_dvd (hn u) he)⟩,hd⟩
  have hm : m (i,d) = d := max_eq_right (Nat.pos_of_dvd_of_pos he (hn u))
  simpa only [hm] using hz (i,d) hr

theorem Coherent.insert (hn : ∀ i, 0 < n i) (h : Coherent n E S (insert u U) a)
    (hs : u ∉ S) :
    ∃ b, Fixed S a b ∧ Coherent n E (insert u S) U b := by
  obtain ⟨z,hz⟩ := h.pin hn (mem_insert_self _ _) hs
  let b := Function.update a u z
  have hb (i) (hi : i ∈ S) : b i = a i :=
    Function.update_of_ne (fun ht : i = u => hs (ht ▸ hi)) _ _
  have hu : b u = z := Function.update_self _ _ _
  refine ⟨b,hb,?_⟩
  intro i hi j hj d hd
  have he := hd.enlarge (subset_insert u U)
  rcases mem_insert.mp hi with rfl|hi₀
  · rcases mem_insert.mp hj with rfl|hj
    · exact Nat.ModEq.refl _
    rw [hu,hb _ hj]
    exact hz _ hj _ he
  rcases mem_insert.mp hj with rfl|hj
  · rw [hu,hb _ hi₀]
    exact (hz _ hi₀ _ he.reverse).symm
  rw [hb _ hi₀,hb _ hj]
  exact h _ hi₀ _ hj _ he

end
end Frontier.Paths
