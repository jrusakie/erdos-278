import Frontier.Packing.Bundle

/-! Integer margins for the reference and the replying placement. -/
namespace Frontier.Packing
open Finset
open scoped Classical
noncomputable section
variable {I : Type} {D q d m : ℕ} {s : Finset I} {w : Finset ℕ}
    {n : I → ℕ} {a c : Vector} {i : I}

theorem upper (hq : 0 < q) (hD : 0 < D) (hc : q.Coprime D)
    (hd : d ∣ q) (hm : m ∣ q) (hs : ∀ i ∈ s, n i ∣ q) (hw : ∀ t ∈ w, t ∣ D)
    (v : Vector) (f : I → ℕ) (r : ℕ) (h : total q (rest n s d v f) * holes D w c < D) :
    ∃ b, lifted n s q d m D w v b < D * (left q m (rest n s d v f) r + 1) := by
  let b := pivot q D f (fun _ => r) c
  have hb (t) (_ : t ∈ w) : b (.inr t) ≡ pack (q*D) q r (c t) [MOD m*t] := Nat.ModEq.refl _
  refine ⟨b,?_⟩
  rw [unpack (a := fun _ => r) hq hD hc hd hm hs hw hb,Nat.mul_add,Nat.mul_one]
  exact (reference _ _ _ _ _ _ _).trans_lt (Nat.add_lt_add_left h _)

theorem lower (hq : 0 < q) (hD : 0 < D) (hc : q.Coprime D)
    (hd : d ∣ q) (hm : m ∣ q) (hs : ∀ i ∈ s, n i ∣ q) (hw : ∀ t ∈ w, t ∣ D)
    (h : ∑ t ∈ w, D/t ≤ D) (u : Vector) (b : I ⊕ ℕ → ℕ) :
    ∃ r, D * left q m (rest n s d u (b ∘ Sum.inl)) r ≤ lifted n s q d m D w u b := by
  let a := fun t => b (.inr t) % q
  choose c _ he using fun t => pack_repr (Nat.mul_pos hq hD) (Nat.dvd_mul_right q D) (b (.inr t))
  have hb (t) (ht : t ∈ w) : b (.inr t) ≡ pack (q*D) q (a t) (c t) [MOD m*t] := by
    unfold a
    rw [he t]
    exact (Nat.mod_modEq _ _).symm.of_dvd (Nat.mul_dvd_mul hm (hw _ ht))
  rw [unpack hq hD hc hd hm hs hw hb]
  exact charge hD hw h q (Nat.pos_of_dvd_of_pos hm hq) _ _ _

theorem single [DecidableEq I] (hi : i ∉ s) (n : I → ℕ) (q d : ℕ)
    (v : Vector) (f : I → ℕ) (r : ℕ) :
    observe n (insert i s) q (fun x => v (x%d)) (pin n i f r) =
      left q (n i) (rest n s d v f) r := by
  rw [observe,left]
  apply sum_congr rfl
  intro x _
  rw [avoid_pin hi]
  unfold rest
  by_cases hx : x ≡ r [MOD n i] <;> simp [Nat.ModEq] at hx ⊢ <;> simp [hx]

theorem same [DecidableEq I] (i : I) (n f : I → ℕ) : pin n i f (f i) = f := by
  unfold pin
  exact Function.update_eq_self _ _

theorem integral {a b c u : ℕ} (h : D*u ≤ a) (he : a ≤ b) (hh : b < D*(c+1)) :
    u ≤ c := by
  by_contra! h'
  exact hh.not_ge ((Nat.mul_le_mul_left D h').trans (h.trans he))

end
end Frontier.Packing
