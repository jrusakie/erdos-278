import Frontier.Conflict.Split

/-! A simultaneous repair involving only one row. If c current
comparisons can change and each forbids at most one of c+1
consecutive choices, at least one choice avoids all c. -/
namespace Frontier.Sieve
open Finset Peel
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {n a b : I → ℕ} {G H : Edges I}
variable {i j u v : I} {d p k r s w h : ℕ} {x : I × ℕ}

def edge (n : I → ℕ) (i j : I) := (n i).gcd (n j)

def loose (n : I → ℕ) (G : Edges I) (i : I) (d : ℕ) :=
  (near G i).filter fun j => ¬ edge n i j ∣ d

def safe (n : I → ℕ) (G : Edges I) (i : I) (d : ℕ) :=
  ∀ j ∈ loose n G i d, (loose n G i d).card < edge n i j / (edge n i j).gcd d

def trial (n : I → ℕ) (G : Edges I) (i : I) (d : ℕ) (a : I → ℕ) :=
  (range ((loose n G i d).card+1)).filter fun t =>
    ∀ j ∈ loose n G i d, ¬ (a i + d*t) ≡ a j [MOD edge n i j]

def turn (n : I → ℕ) (G : Edges I) (i : I) (d : ℕ) (a : I → ℕ) :=
  let t := trial n G i d a
  Function.update a i (a i + d * if h : t.Nonempty then t.min' h else 0)

theorem mem_loose : j ∈ loose n G i d ↔ (i,j) ∈ G ∧ ¬ edge n i j ∣ d := by
  rw [loose,mem_filter,mem_near]

theorem fresh (hn : ∀ i, 0 < n i) (hs : safe n G i d) (a : I → ℕ) :
    (trial n G i d a).Nonempty := by
  let R := loose n G i d
  by_contra ht
  have hh (t : ℕ) : ∃ j, t < R.card+1 → j ∈ R ∧ (a i+d*t) ≡ a j [MOD edge n i j] := by
    by_cases h : t < R.card+1
    · by_contra hx
      exact ht ⟨t,mem_filter.mpr ⟨mem_range.mpr h,
        fun j hj hh => hx ⟨j,fun _ => ⟨hj,hh⟩⟩⟩⟩
    exact ⟨i,fun hu => (h hu).elim⟩
  choose f hf using hh
  obtain ⟨x,hx,y,hy,he,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [card_range]; omega : R.card < (range (R.card+1)).card)
    (fun t h => (hf t (mem_range.mp h)).1)
  have hh₁ := hf x (mem_range.mp hx)
  have hh₂ := hf y (mem_range.mp hy)
  rw [eq] at hh₁
  have hg := Nat.gcd_pos_of_pos_left (n (f y)) (hn i)
  have hv := (Nat.ModEq.refl (a i)).add_left_cancel (hh₁.2.trans hh₂.2.symm)
  have hm := hv.cancel_left_div_gcd hg
  have hr : R.card < edge n i (f y) / (edge n i (f y)).gcd d := hs _ hh₂.1
  exact he (hm.eq_of_lt_of_lt ((mem_range_succ_iff.mp hx).trans_lt hr)
    ((mem_range_succ_iff.mp hy).trans_lt hr))

theorem turn_avoids (hn : ∀ i, 0 < n i) (hs : safe n G i d) (a : I → ℕ)
    (hj : j ∈ loose n G i d) : ¬ turn n G i d a i ≡ a j [MOD edge n i j] := by
  have ht := fresh hn hs a
  simp only [turn,Function.update_self,dite_eq_left ht]
  exact (mem_filter.mp (min'_mem _ ht)).2 j hj

end
end Frontier.Sieve
