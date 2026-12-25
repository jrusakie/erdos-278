import Frontier.Route.Letters

/-! A digit imposes precisely one equality test between any two users. -/
namespace Frontier.Route
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} {n a : I → ℕ} {q p : ℕ}

theorem point (n a : I → ℕ) (i j : I) :
    graph n a i j ↔ ∃ x, x ≡ a i [MOD n i] ∧ x ≡ a j [MOD n j] := by
  constructor
  · intro h
    obtain ⟨x,hi,hj⟩ := Nat.chineseRemainder' (show a i ≡ a j [MOD (n i).gcd (n j)] from h)
    exact ⟨x,hi,hj⟩
  · rintro ⟨x,hi,hj⟩
    exact (hi.symm.of_dvd (Nat.gcd_dvd_left _ _)).trans (hj.of_dvd (Nat.gcd_dvd_right _ _))

theorem letter (hp : p.Prime) {m x y : ℕ} :
    x ≡ y [MOD m.gcd p] ↔ (p ∣ m → x ≡ y [MOD p]) := by
  by_cases h : p ∣ m
  · rw [Nat.gcd_eq_right h]
    exact ⟨fun he _ => he,fun he => he h⟩
  · rw [((hp.coprime_iff_not_dvd.mpr h).symm).gcd_eq_one]
    exact ⟨fun _ h' => (h h').elim,fun _ => Nat.modEq_one⟩

def word (q p : ℕ) (y z : I → ℕ) := fun i => pack q p (y i) (z i)

theorem one_digit (hq : 0 < q) (hp : p.Prime) (hd : p ∣ q) (hs : ∀ i, n i ∣ q)
    (y z : I → ℕ) (hy : ∀ i, y i < p) :
    graph n (word q p y z) =
      gated (graph (rest n p) z) (fun i => p ∣ n i) y := by
  funext i j
  apply propext
  rw [point,gated,point]
  constructor
  · rintro ⟨x,hx,hx'⟩
    obtain ⟨t,_,ht⟩ := pack_repr hq hd x
    have H (k) (h : x ≡ word q p y z k [MOD n k]) :
        (p ∣ n k → x%p ≡ y k [MOD p]) ∧ t ≡ z k [MOD rest n p k] := by
      rw [← letter hp]
      apply (pack_iff hq hd (hs k) _ _ _ _).mp
      rw [ht]
      exact ((Nat.mod_modEq _ _).of_dvd (hs k)).trans h
    obtain ⟨hi,h₁⟩ := H i hx
    obtain ⟨hj,h₂⟩ := H j hx'
    exact ⟨⟨t,h₁,h₂⟩,fun h h' =>
      ((hi h).symm.trans (hj h')).eq_of_lt_of_lt (hy i) (hy j)⟩
  · rintro ⟨⟨t,ht,ht'⟩,he⟩
    let x := if p ∣ n i then y i else y j
    have h₁ : p ∣ n i → x ≡ y i [MOD p] := by
      intro hi
      simp only [x,hi,↓reduceIte,Nat.ModEq.refl]
    have h₂ : p ∣ n j → x ≡ y j [MOD p] := by
      intro hj
      unfold x
      split
      · next hi => rw [he hi hj]
      · exact Nat.ModEq.refl _
    exact ⟨pack q p x t, (pack_iff hq hd (hs i) x (y i) t (z i)).mpr ⟨(letter hp).mpr h₁,ht⟩,
      (pack_iff hq hd (hs j) x (y j) t (z j)).mpr ⟨(letter hp).mpr h₂,ht'⟩⟩

theorem decompose (hq : 0 < q) (hp : p.Prime) (hd : p ∣ q) (hs : ∀ i, n i ∣ q)
    (a : I → ℕ) : ∃ z, graph n a =
      gated (graph (rest n p) z) (fun i => p ∣ n i) (fun i => a i%p) := by
  choose z _ hz using fun i => pack_repr hq hd (a i)
  refine ⟨z,?_⟩
  rw [← one_digit hq hp hd hs _ _ (fun i => Nat.mod_lt _ hp.pos)]
  funext i j
  apply propext
  unfold graph word
  rw [hz,hz]
  unfold Nat.ModEq
  rw [Nat.mod_mod_of_dvd _ ((Nat.gcd_dvd_left _ _).trans (hs _)),
    Nat.mod_mod_of_dvd _ ((Nat.gcd_dvd_left _ _).trans (hs _))]

end
end Frontier.Route
