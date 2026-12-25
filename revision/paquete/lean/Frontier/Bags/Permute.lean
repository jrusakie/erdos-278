import Frontier.Bags.Generate

/-! A short sequence of transpositions extends an injective
partial dictionary between two lists of letters. -/
namespace Frontier.Bags
open Finset Sieve
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c : I → ℕ} {S A B U V : Finset I}
variable {F K : Finset (Finset I)} {i j : I} {d r p q t h w : ℕ}

def rename {J : Type*} (x y : I → J) : List I → J → J
  | [] => id
  | i::l =>
    let f := rename x y l
    (Equiv.swap (f (x i)) (y i)) ∘ f

variable {J : Type*} {x y : I → J}

theorem injective (x y : I → J) (l : List I) : Function.Injective (rename x y l) := by
  induction l with
  | nil => exact Function.injective_id
  | cons i l ih => exact (Equiv.swap _ _).injective.comp ih

theorem maps (l : List I) (h : ∀ i ∈ l, ∀ j ∈ l, x i = x j ↔ y i = y j) :
    ∀ i ∈ l, rename x y l (x i) = y i := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hh := ih (fun u hu v hv => h u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))
    intro j hj
    rw [rename,Function.comp_apply]
    by_cases he : x i = x j
    · rw [← he,Equiv.swap_apply_left]
      exact (h i (List.mem_cons_self ..) j hj).mp he
    have hu := (List.mem_cons.mp hj).resolve_left (by rintro rfl; exact he rfl)
    have hv : y j ≠ y i := fun e => he ((h i (List.mem_cons_self ..) _ hj).mpr e.symm)
    have hx : rename x y l (x j) ≠ rename x y l (x i) :=
      (injective x y l).ne (Ne.symm he)
    rw [Equiv.swap_apply_of_ne_of_ne hx (by rwa [hh j hu]),hh j hu]

def readAt (hp : 0 < p) (a : I → ℕ) (k : ℕ) (i : I) : Fin p :=
  ⟨letter p k (a i),Nat.mod_lt _ hp⟩

def group (S : Finset I) (a : I → ℕ) (p k : ℕ) (i : I) :=
  S.filter fun j => a j ≡ a i [MOD p^k]

def permute (hp : 0 < p) (S : Finset I) (a b : I → ℕ) (i : I) (k : ℕ) :=
  (rename (readAt hp a k) (readAt hp b k) (group S a p k i).toList (readAt hp a k i)).val

theorem short (hp : 0 < p) (S : Finset I) (a b : I → ℕ) (i : I) (k : ℕ) :
    permute hp S a b i k < p := Fin.isLt _

theorem same_group (S : Finset I) (ha : a i ≡ a j [MOD p^t]) :
    group S a p t i = group S a p t j := by
  ext u
  rw [group,group,mem_filter,mem_filter]
  exact and_congr_right (fun _ => ⟨fun h => h.trans ha,fun h => h.trans ha.symm⟩)

theorem same_letter (hp : 0 < p) (S : Finset I) (b : I → ℕ) (ha : a i ≡ a j [MOD p^t]) :
    permute hp S a b i t = permute hp S a b j t ↔ letter p t (a i) = letter p t (a j) := by
  rw [permute,permute,same_group S ha]
  exact ⟨fun h => congrArg Fin.val (injective _ _ _ (Fin.ext h)),
    fun h => congrArg (fun z => (rename (readAt hp a t) (readAt hp b t)
      (group S a p t j).toList z).val) (Fin.ext h : readAt hp a t i = readAt hp a t j)⟩

end
end Frontier.Bags
