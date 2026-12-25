import Frontier.Orbit.Force

/-! Patterns at each prime, with rows disappearing at different depths.
The conditions are intrinsic and do not use hole counts. -/
namespace Frontier.Orbit
open Finset Relabel Menu
open scoped Classical
noncomputable section
variable {I : Type*} {n a b : I → ℕ} {s : Finset I} {d : ℕ}
variable {p : ℕ}

abbrev Layers (I : Type*) := ℕ → I → I → Prop

def active (n : I → ℕ) (s : Finset I) (d p k : ℕ) (i : I) := i ∈ s ∧ p^k ∣ lowSize n d i

def branch (n : I → ℕ) (s : Finset I) (d p : ℕ) (a : I → ℕ) : Layers I :=
  fun k i j => active n s d p k i ∧ active n s d p k j ∧ a i ≡ a j [MOD p^k]

def palette (n : I → ℕ) (s : Finset I) (d p : ℕ) :=
  (univ : Finset (Choice n s d)).image fun x => branch n s d p (place x)

theorem agree (h : ∀ k i, active n s d p k i → a i ≡ b i [MOD p^k]) :
    branch n s d p a = branch n s d p b := by
  funext k i j
  apply propext
  refine and_congr_right fun hi => and_congr_right fun hj => ?_
  have h₁ := h _ _ hi
  have h₂ := h _ _ hj
  exact ⟨fun he => h₁.symm.trans (he.trans h₂),fun he => h₁.trans (he.trans h₂.symm)⟩

theorem in_palette (h : Private n s d) (p : ℕ) (a : I → ℕ) :
    branch n s d p a ∈ palette n s d p :=
  mem_image.mpr ⟨record h a,mem_univ _,agree (fun _ _ hi => (congruent h a _ hi.1).of_dvd hi.2)⟩

abbrev Pattern (n : I → ℕ) (s : Finset I) (d : ℕ) :=
  (p : ↥d.primeFactors) → ↥(palette n s d p)

def pattern (h : Private n s d) (a : I → ℕ) : Pattern n s d :=
  fun _ => ⟨_,in_palette h _ a⟩

theorem pattern_iff (h : Private n s d) :
    pattern h a = pattern h b ↔ Same (lowSize n d) s a b := by
  constructor
  · intro he i hi j hj e h₁ h₂
    have hh (p k : ℕ) (hp : p.Prime) (hk : p^k ∣ e) :
        a i ≡ a j [MOD p^k] ↔ b i ≡ b j [MOD p^k] := by
      by_cases hz : k = 0
      · rw [hz,pow_zero]
        exact iff_of_true Nat.modEq_one Nat.modEq_one
      have hm := Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self p hz).trans
        (hk.trans (h₁.trans (Nat.gcd_dvd_right _ _))),h.dpos.ne'⟩
      have hb : branch n s d p a = branch n s d p b := congrArg Subtype.val
        (congrFun he ⟨p,hm⟩)
      have ha : active n s d p k i := ⟨hi,hk.trans h₁⟩
      have hc : active n s d p k j := ⟨hj,hk.trans h₂⟩
      simpa only [branch,ha,hc,true_and] using Iff.of_eq (congrFun (congrFun (congrFun hb k) i) j)
    exact ⟨fun hx => check_prime_power fun p k hp hk => (hh p k hp hk).mp (hx.of_dvd hk),
      fun hx => check_prime_power fun p k hp hk => (hh p k hp hk).mpr (hx.of_dvd hk)⟩
  intro he
  funext p
  apply Subtype.ext
  change branch n s d p a = branch n s d p b
  funext k i j
  apply propext
  exact and_congr_right fun hi => and_congr_right fun hj => he i hi.1 j hj.1 _ hi.2 hj.2

theorem surjective (h : Private n s d) : Function.Surjective (pattern h) := by
  intro z
  have hx (p : ↥d.primeFactors) : ∃ a : I → ℕ, branch n s d p a = (z p).val := by
    obtain ⟨x,_,he⟩ := mem_image.mp (z p).property
    exact ⟨place x,he⟩
  choose b hb using hx
  let c (p) (i) := if hp : p ∈ d.primeFactors then b ⟨p,hp⟩ i else 0
  let g (i) := Nat.chineseRemainderOfFinset
    (fun p => c p i) (fun p : ℕ => p ^ d.factorization p) d.primeFactors
    (fun _ hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (fun _ ha _ hb hab => Nat.Coprime.pow _ _
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
        (Nat.prime_of_mem_primeFactors hb)).mpr hab))
  refine ⟨fun i => (g i).val,?_⟩
  funext p
  apply Subtype.ext
  rw [← hb]
  apply agree
  intro k i hi
  have hp := Nat.prime_of_mem_primeFactors p.property
  have he := (g i).property p p.property
  have hl := (hp.pow_dvd_iff_le_factorization h.dpos.ne').mp
    (hi.2.trans (Nat.gcd_dvd_right _ _))
  simp only [c,dite_eq_left p.property] at he
  exact he.of_dvd (pow_dvd_pow _ hl)

end
end Frontier.Orbit
