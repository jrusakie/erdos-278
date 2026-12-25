import Frontier.Balance.World

/-! No change in normalization between the product allocation cost
and the number of holes in the joint period. -/
namespace Frontier.Balance
open Finset
open scoped Classical
noncomputable section
open Barrier Orbit Menu
variable {s t : Finset ℕ} {k d : ℕ}

def places (hd : 0 < d) (b : Vector) : ℕ → Fin d :=
  fun p => ⟨b (d*p)%d,Nat.mod_lt _ hd⟩

theorem block (hd : 0 < d) (hi : Independent s) (hn : s.Nonempty)
    (b : Vector) (x : Fin d) :
    profile Family.size (rows d s) d b x.val = part s (bin s (places hd b) x) := by
  rw [factors (private_rows hd hi hn) b x.isLt,rows,part,
    prod_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hd he)]
  refine prod_congr rfl fun p hp => ?_
  rw [(low hd (hi.large _ hp)).2.1,(low hd (hi.large _ hp)).2.2]
  apply if_congr _ rfl rfl
  simp only [bin,mem_filter,hp,true_and,Nat.ModEq,Nat.mod_eq_of_lt x.isLt,places,Fin.ext_iff]
  exact eq_comm

theorem literal (hd : 0 < d) (hi : Independent s) (hn : s.Nonempty)
    (ht : Disjoint t (rows d s))
    (hg : (spanOf Family.size t).gcd (spanOf Family.size (rows d s)) = d) (a b : Vector) :
    (clear Family.size (t ∪ rows d s) (stitch t a b)).card =
      cost s (vec t d a) (places hd b) := by
  rw [Cut.glue Family.positive ht hg,← Fin.sum_univ_eq_sum_range,cost]
  exact sum_congr rfl fun i _ =>
    congrArg (vec t d a i * ·) (block hd hi hn b i)

theorem realize (hd : 0 < d) (a : ℕ → Fin d) :
    places hd (fun n => (a (n/d)).val) = a := by
  funext p
  apply Fin.ext
  simp [places,Nat.mul_div_cancel_left _ hd,Nat.mod_eq_of_lt (a p).isLt]

theorem same {J : Type} [Fintype J] {u v : J → ℕ} {x y : ℕ → J} (e : J ≃ J)
    (hu : ∀ i, u (e i) = v i) (hx : ∀ p ∈ s, x p = e (y p)) :
    cost s u x = cost s v y := by
  unfold cost
  rw [← Equiv.sum_comp e (entry s u x)]
  apply sum_congr rfl
  intro i _
  rw [entry,entry,hu]
  have hb : bin s x (e i) = bin s y i :=
    filter_congr (fun p hp => by rw [hx p hp,e.apply_eq_iff_eq])
  rw [hb]

end
end Frontier.Balance
