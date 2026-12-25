import Frontier.Glue.Retract

/-! Each row may specify a whole function on the cells. Exactly which
functions can be chosen independently, uniformly over low labels? -/
namespace Frontier.Glue
open Finset
open scoped Classical
noncomputable section

variable {V : Type*}
variable {r n : V → ℕ} {t : Finset V} {d : ℕ} {U : ℕ → Finset V} {C : ℕ → V → ℕ}

def RowTest (n : V → ℕ) (t : Finset V) (d : ℕ) (i : V) (F : ℕ → ℕ) :=
  ∀ j ∈ t, i ≠ j → ∀ x < d, ∀ y < d,
    x ≡ y [MOD (n i).gcd d] → x ≡ y [MOD (n j).gcd d] →
    F x ≡ F y [MOD (rest n d i).gcd (rest n d j)]

theorem corrector (hn : ∀ i, 0 < n i) (hd : 0 < d) {i : V} (hi : i ∈ t)
    {F : ℕ → ℕ} (h : RowTest n t d i F) (a : ℕ) :
    ∃ G : ℕ → ℕ,
      (∀ x < d, x ≡ a [MOD (n i).gcd d] → F x + G x ≡ 0 [MOD rest n d i]) ∧
      (∀ j ∈ t, i ≠ j → ∀ x y, x ≡ y [MOD (n j).gcd d] →
          G x ≡ G y [MOD rest n d j]) := by
  obtain ⟨P,hP,hb,hx,hg⟩ := retract hd (Nat.gcd_dvd_right (n i) d) a
  let M := spanOf (rest n d) t
  have hp : 0 < M := span_pos (Cut.positive hn d) _
  have hm : rest n d i ∣ M := dvd_lcm hi
  refine ⟨fun x => opposite M (low M (rest n d i) (F (P x))),?_,?_⟩
  · intro x hl he
    dsimp only
    rw [hx x hl he]
    exact ((low_left hp hm (F x)).symm.add_right _).trans ((cancels hp _).of_dvd hm)
  · intro j hj hij x y hxy
    have hc := h j hj hij _ (hP x) _ (hP y) ((hb x).trans (hb y).symm)
      (hg _ (Nat.gcd_dvd_right _ _) x y hxy)
    rw [Nat.gcd_comm] at hc
    exact flip hp (dvd_lcm hj) (low_right hp (Cut.positive hn d i) (dvd_lcm hj) hc)

theorem superpose (hn : ∀ i, 0 < n i) (hd : 0 < d)
    (h : ∀ i ∈ t, RowTest n t d i (fun x => C x i)) (b : V → ℕ) :
    Coordinated (rest n d) d (slice n t d b) C := by
  have h₀ (i : V) : ∃ G : ℕ → ℕ, i ∈ t →
      (∀ x < d, x ≡ b i [MOD (n i).gcd d] → C x i + G x ≡ 0 [MOD rest n d i]) ∧
      (∀ j ∈ t, i ≠ j → ∀ x y, x ≡ y [MOD (n j).gcd d] →
          G x ≡ G y [MOD rest n d j]) := by
    by_cases hi : i ∈ t
    · obtain ⟨G,hG⟩ := corrector hn hd hi (h i hi) (b i)
      exact ⟨G,fun _ => hG⟩
    · exact ⟨fun _ => 0,fun h => (hi h).elim⟩
  choose F hF using h₀
  refine ⟨fun j => ∑ i ∈ t.erase j, F i (b j),fun x => ∑ i ∈ t, F i x,?_⟩
  intro x hx j hj
  obtain ⟨hj,hb⟩ := mem_filter.mp hj
  dsimp only
  rw [← add_sum_erase t (fun i => F i x) hj,← Nat.add_assoc]
  have he : ∑ i ∈ t.erase j, F i x ≡ ∑ i ∈ t.erase j, F i (b j) [MOD rest n d j] := by
    refine sum_mod ?_
    intro i hi
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    exact (hF i hi).2 j hj hne x _ hb
  simpa only [zero_add] using ((hF j hj).1 x hx hb).add he

end
end Frontier.Glue
