import Frontier.Anchor.Sheet

/-! A strict improvement of an entire placement by moving one row.
The old high letter guarantees at least one active slice. -/
namespace Frontier.Anchor
open Finset Orbit
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
theorem account (hp : Private n s d) (h : Block n s d q A)
    (hs : i ∈ s) (hi : q ∣ low n d i) {u c : ℕ} (hu : u < q)
    (hb : b i ≡ pack d q u c [MOD low n d i])
    (ha : ∀ k ∈ s.erase i, b k = a k) :
    (clear n s b).card + (∑ z ∈ range (d/q), rebate n s d q a i c u z) =
      ∑ z ∈ range (d/q), ∑ y ∈ range q, rest n d i * gain n s d q a i z y := by
  rw [clear_size,profile_total hp.dpos,pack_sum hp.dpos h.divides,← sum_add_distrib]
  exact sum_congr rfl fun z _ => sheet hp h hs hi hu hb ha z

theorem improve (hp : Private n s d) (h : Block n s d q A)
    (hs : i ∈ s) (hi : q ∣ low n d i) (hj : j ∈ A) (hn : i ≠ j)
    (hc : a i ≡ a j [MOD q]) {w : ℕ} (hw : EmptyAt A a q w)
    (hr : Strong (rest n d) (users ((others n s d q A).erase i) a q w) j) :
    ∃ b : I → ℕ, (∀ k, k ≠ i → b k = a k) ∧ b i ≡ w [MOD q] ∧
      (clear n s b).card < (clear n s a).card := by
  obtain ⟨c,hc',hv⟩ := pack_repr hp.dpos h.divides (a i)
  let b := Function.update a i (pack d q w c)
  have hb : b i = pack d q w c := Function.update_self _ _ _
  have hb' (k) (hk : k ≠ i) : b k = a k := Function.update_of_ne hk _ _
  refine ⟨b,hb',by rw [hb]; exact pack_left hp.dpos h.divides _ _,?_⟩
  have ha : a i ≡ pack d q (a i % q) c [MOD low n d i] := by
    rw [hv]
    exact (Nat.mod_modEq _ _).symm.of_dvd (Nat.gcd_dvd_right _ _)
  have hu := Nat.mod_lt (a i) (Nat.pos_of_dvd_of_pos h.divides hp.dpos)
  have h₁ := account hp h hs hi hu ha (a:=a) (fun _ _ => rfl)
  have h₂ := account hp h hs hi hw.1 (b:=b) (c:=c)
    (by rw [hb]) (fun k hk => hb' k (mem_erase.mp hk).1)
  have hg (z) := strict hp h hj hn ((Nat.mod_modEq _ _).trans hc) hw hr z
  have ht : (∑ z ∈ range (d/q), rebate n s d q a i c (a i % q) z) <
      ∑ z ∈ range (d/q), rebate n s d q a i c w z := by
    apply sum_lt_sum
    · intro z _
      unfold rebate
      split
      · exact (hg z).le
      exact le_rfl
    refine ⟨c,mem_range.mpr hc',?_⟩
    rw [rebate,rebate,ite_eq_left Nat.ModEq.rfl,ite_eq_left Nat.ModEq.rfl]
    exact hg c
  omega

def Optimal (n : I → ℕ) (s : Finset I) (a : I → ℕ) :=
  ∀ b : I → ℕ, (clear n s a).card ≤ (clear n s b).card

theorem separated (hp : Private n s d) (h : Block n s d q A) (ha : Optimal n s a)
    (hs : i ∈ s) (hi : q ∣ low n d i) (hj : j ∈ A) (hn : i ≠ j) :
    ¬a i ≡ a j [MOD q] := by
  intro hc
  obtain ⟨w,hw,hr⟩ := target hp h hs hi hj hn hc
  obtain ⟨b,_,_,hb⟩ := improve hp h hs hi hj hn hc hw hr
  exact hb.not_ge (ha b)

end
end Frontier.Anchor
