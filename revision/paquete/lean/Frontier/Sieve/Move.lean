import Frontier.Sieve.Hit

/-! Drop both orientations. Applying the reverse move restores
every other comparison, including every retained meeting. -/
namespace Frontier.Sieve
open Finset Peel
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {n a b : I → ℕ} {G H : Edges I}
variable {i j u v : I} {d p k r s w h : ℕ} {x : I × ℕ}
open Conflict

def keep (n : I → ℕ) (i : I) (d : ℕ) (u v : I) :=
  (u=i ∨ v=i) → edge n u v ∣ d

def erase (n : I → ℕ) (G : Edges I) (i : I) (d : ℕ) :=
  G.filter fun e => keep n i d e.1 e.2

def step (n : I → ℕ) (G : Edges I) (x : I × ℕ) :=
  if safe n G x.1 x.2 then erase n G x.1 x.2 else G

omit [Fintype I] in
theorem mem_erase : (u,v) ∈ erase n G i d ↔ (u,v) ∈ G ∧ keep n i d u v := mem_filter

omit [Fintype I] in
theorem keep_symm : keep n i d u v ↔ keep n i d v u := by
  rw [keep,keep,or_comm,edge,edge,Nat.gcd_comm]

omit [Fintype I] in
theorem simple_erase (hG : Simple G) : Simple (erase n G i d) := by
  intro u v h
  obtain ⟨he,hk⟩ := mem_erase.mp h
  exact ⟨(hG u v he).1,mem_erase.mpr ⟨(hG u v he).2,keep_symm.mp hk⟩⟩

theorem other (hu : u ≠ i) : turn n G i d a u = a u := Function.update_of_ne hu _ _

theorem holds (hg : edge n i j ∣ d) (a : I → ℕ) :
    turn n G i d a i ≡ a i [MOD edge n i j] := by
  simp only [turn,Function.update_self]
  exact ((show (a i + d*(if h : (trial n G i d a).Nonempty then
      (trial n G i d a).min' h else 0)) ≡ a i [MOD d] from
    Nat.add_mul_mod_self_left _ _ _).of_dvd hg)

theorem at_row (hn : ∀ i, 0 < n i) (hG : Simple G) (hs : safe n G i d)
    (a : I → ℕ) (he : (i,j) ∈ G) :
    (i,j) ∈ graph n (turn n G i d a) ↔ keep n i d i j ∧ (i,j) ∈ graph n a := by
  rw [mem_graph,mem_graph,other (hG i j he).1.symm]
  by_cases hh : edge n i j ∣ d
  · have hm := holds (G:=G) hh a
    exact ⟨fun h => ⟨fun _ => hh,hm.symm.trans h⟩,fun h => hm.trans h.2⟩
  exact ⟨fun h => (turn_avoids hn hs a (mem_loose.mpr ⟨he,hh⟩) h).elim,
    fun h => (hh (h.1 (Or.inl rfl))).elim⟩

theorem swap (n a : I → ℕ) (i j : I) : (i,j) ∈ graph n a ↔ (j,i) ∈ graph n a := by
  rw [mem_graph,mem_graph,Nat.gcd_comm]
  exact ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩

theorem repair (hn : ∀ i, 0 < n i) (hG : Simple G) (hs : safe n G i d) (a : I → ℕ) :
    outcome n G (turn n G i d a) = outcome n (erase n G i d) a := by
  ext ⟨u,v⟩
  rw [mem_outcome,mem_outcome,mem_erase,and_assoc]
  refine and_congr_right (fun he => ?_)
  by_cases hu : u=i
  · subst u; exact at_row hn hG hs a he
  by_cases hv : v=i
  · subst v
    rw [swap,keep_symm,swap n a]
    exact at_row hn hG hs a (hG u i he).2
  rw [mem_graph,mem_graph,other hu,other hv]
  exact ⟨fun h => ⟨fun e => (e.elim hu hv).elim,h⟩,fun h => h.2⟩

end
end Frontier.Sieve
