import Frontier.Anchor.Exchange

/-! If there is a single free letter then the entire residual group
must use it. This conclusion needs no estimate for the period. -/
namespace Frontier.Anchor
open Finset Orbit
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
def Separate (n : I → ℕ) (s : Finset I) (d q : ℕ) (A : Finset I) (a : I → ℕ) :=
  ∀ i ∈ s, q ∣ low n d i → ∀ j ∈ A, i ≠ j → ¬a i ≡ a j [MOD q]

theorem injective (h : Block n s d q A) (ha : Separate n s d q A a) :
    Set.InjOn (fun i => a i % q) (↑A : Set I) := by
  intro i hi j hj he
  by_contra hn
  exact ha i (h.subset hi) (h.single _ hi ▸ dvd_rfl) j hj hn he

theorem unused (ha : Separate n s d q A a) (hs : i ∈ s) (hi : q ∣ low n d i)
    (hn : i ∉ A) : a i % q ∉ A.image (fun j => a j % q) := by
  intro hm
  obtain ⟨j,hj,h⟩ := mem_image.mp hm
  exact ha i hs hi j hj (fun he => hn (he.symm ▸ hj)) h.symm

theorem same (h : Block n s d q A) (hc : A.card+1 = q) (ha : Separate n s d q A a)
    (hs : i ∈ s) (hi : q ∣ low n d i) (hn : i ∉ A)
    (ht : j ∈ s) (hj : q ∣ low n d j) (hn' : j ∉ A) : a i ≡ a j [MOD q] := by
  let V := A.image (fun k => a k % q)
  have he : 0 < q := Nat.zero_lt_of_lt h.large
  have hh : insert (a i % q) V = range q := by
    apply eq_of_subset_of_card_le
    · intro k hk
      rcases mem_insert.mp hk with rfl|hm
      · exact mem_range.mpr (Nat.mod_lt _ he)
      obtain ⟨k,_,rfl⟩ := mem_image.mp hm
      exact mem_range.mpr (Nat.mod_lt _ he)
    rw [card_range,card_insert_of_notMem (unused ha hs hi hn),
      card_image_of_injOn (injective h ha),hc]
  have hx : a j % q ∈ insert (a i % q) V := hh.symm ▸ mem_range.mpr (Nat.mod_lt _ he)
  exact Eq.symm ((mem_insert.mp hx).resolve_right (unused ha ht hj hn'))

theorem forced (hp : Private n s d) (h : Block n s d q A) (hc : A.card+1 = q)
    (ha : Optimal n s a) (hs : i ∈ s) (hi : q ∣ low n d i) (hn : i ∉ A)
    (ht : j ∈ s) (hj : q ∣ low n d j) (hn' : j ∉ A) : a i ≡ a j [MOD q] :=
  same h hc (fun _ hx hy _ hz hw => separated hp h ha hx hy hz hw)
    hs hi hn ht hj hn'

end
end Frontier.Anchor
