import Frontier.Conflict.Order

/-! No coprimality is required between a prefix length d and any
residual modulus. The ambient rectangle has size d times the period. -/
namespace Frontier.Conflict
open Finset Peel
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {n a b x y : I → ℕ}
variable {G H J C S T U : Edges I} {e : I × I} {i j : I} {d p : ℕ}

def Fits (n : I → ℕ) (d : ℕ) (x a : I → ℕ) :=
  ∀ i, a i ≡ x i [MOD (n i).gcd d]

def build (n : I → ℕ) (d : ℕ) (x a : I → ℕ) :=
  Peel.join (d * period n) d x a

def state (n : I → ℕ) (d : ℕ) (x : I → ℕ) := remain univ.offDiag n d x

theorem full (n : I → ℕ) (d : ℕ) (x a : I → ℕ)
    (hn : ∀ i, 0 < n i) (hd : 0 < d) : Fits n d x (build n d x a) := by
  intro i
  exact (pack_left (Nat.mul_pos hd (show 0 < period n from span_pos hn _))
    (dvd_mul_right _ _) _ _).of_dvd (Nat.gcd_dvd_right _ _)

theorem split (hn : ∀ i, 0 < n i) (hd : 0 < d) (x a : I → ℕ) :
    outcome n G (build n d x a) = outcome (rest n d) (remain G n d x) a := by
  have hq := Nat.mul_pos hd (show 0 < period n from span_pos hn _)
  ext ⟨i,j⟩
  have hh : (n i).gcd (n j) ∣ d * period n :=
    (Nat.gcd_dvd_left _ _).trans ((show n i ∣ period n from dvd_lcm (mem_univ i)).trans
      (dvd_mul_left _ _))
  rw [mem_outcome,mem_outcome,mem_remain,mem_graph,mem_graph,build,Peel.join,Peel.join,
    pack_iff hq (dvd_mul_right _ _) hh,residual_pair (hn i) (hn j) hd]
  exact and_assoc.symm

theorem represent (hn : ∀ i, 0 < n i) (hd : 0 < d) (ha : Fits n d x a) :
    ∃ b, ∀ i, build n d x b i ≡ a i [MOD n i] := by
  have hq := Nat.mul_pos hd (show 0 < period n from span_pos hn _)
  have hc : d ∣ d * period n := dvd_mul_right _ _
  choose b _ hb using fun i => pack_repr hq hc (a i)
  refine ⟨b,?_⟩
  intro i
  have hh : n i ∣ d * period n :=
    (show n i ∣ period n from dvd_lcm (mem_univ i)).trans (dvd_mul_left _ _)
  refine Nat.ModEq.trans ?_ ((Nat.mod_modEq _ _).of_dvd hh)
  rw [← hb,build,Peel.join,pack_iff hq hc hh]
  exact ⟨(ha i).symm.trans ((Nat.mod_modEq _ _).symm.of_dvd (Nat.gcd_dvd_right _ _)),
    Nat.ModEq.refl _⟩

theorem same (ha : ∀ i, a i ≡ b i [MOD n i]) : graph n a = graph n b := by
  ext ⟨i,j⟩
  rw [mem_graph,mem_graph]
  have hi := (ha i).of_dvd (Nat.gcd_dvd_left _ (n j))
  have hj := (ha j).of_dvd (Nat.gcd_dvd_right (n i) _)
  exact ⟨fun h => hi.symm.trans (h.trans hj),fun h => hi.trans (h.trans hj.symm)⟩

theorem nested : Compact.Nested n univ a b ↔
    outcome n univ.offDiag a ⊆ outcome n univ.offDiag b := by
  constructor
  · intro h
    exact inter_subset_inter Subset.rfl (sub.mpr h)
  intro h i hi j hj he
  by_cases hh : i = j
  · subst j; exact Nat.ModEq.refl _
  have hx : (i,j) ∈ outcome n univ.offDiag a := mem_outcome.mpr
    ⟨mem_offDiag.mpr ⟨hi,hj,hh⟩, (mem_graph n a i j).mpr he⟩
  exact (mem_graph _ _ _ _).mp (mem_outcome.mp (h hx)).2

end
end Frontier.Conflict
