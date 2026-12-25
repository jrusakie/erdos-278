import Frontier.Packing.Tile

/-! Hit one letter in a chosen surviving fibre. -/
namespace Frontier.Packing
open Finset
open scoped Classical
noncomputable section
variable {D q p b : ℕ} {s A : Finset ℕ} {a : Vector}

def extend (a : Vector) (D q p b : ℕ) :=
  pin id (D*p) a (pack (q*p) q b 0)

theorem thinner (hn : D*p ∉ s) (h : onCells D A s a) (q b : ℕ) :
    onCells D A (insert (D*p) s) (extend a D q p b) :=
  fun x hx => h _ ((avoid_pin hn id _ _ x).mp hx).2

theorem mark (hq : 0 < q) (hp : 0 < p) (hc : q.Coprime p)
    (hd : D ∣ q) (hs : ∀ i ∈ s, i ∣ q) (hn : D*p ∉ s)
    (a : Vector) (hb : b < D) :
    holes (q*p) (insert (D*p) s) (extend a D q p b) + project q D (free id s a) b =
      p * holes q s a := by
  let f := free id s a
  let g := free id (insert (D*p) s) (extend a D q p b)
  have he (x y : ℕ) (hy : y < p) :
      g (pack (q*p) q x y) + (if y = 0 then if x%D = b then f x else 0 else 0) = f x := by
    have hu := split hq hp hc hd (dvd_refl p) x y b 0
    simp only [Nat.ModEq,Nat.mod_eq_of_lt hy,Nat.zero_mod,Nat.mod_eq_of_lt hb] at hu
    unfold g f free extend
    rw [avoid_pin hn,still hq hp (n := id) hs]
    simp only [id_eq,Ne,hu]
    split_ifs <;> first | rfl | omega | tauto
  have hh : (∑ y ∈ range p, ∑ x ∈ range q,
      if y = 0 then if x%D = b then f x else 0 else 0) = project q D f b := by
    rw [sum_comm]
    unfold project
    apply sum_congr rfl
    intro x _
    rw [sum_ite_eq',ite_eq_left (mem_range.mpr hp)]
  change (∑ w ∈ range (q*p), g w) + project q D f b = p * ∑ x ∈ range q, f x
  rw [blocks hq hp,← hh,← sum_add_distrib]
  calc
    _ = ∑ _ ∈ range p, ∑ x ∈ range q, f x := by
      apply sum_congr rfl
      intro y hy
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun x _ => he x y (mem_range.mp hy))
    _ = _ := by simp

end
end Frontier.Packing
