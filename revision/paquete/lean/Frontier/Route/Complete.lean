import Frontier.Route.Digit

/-! A justified order of the single-edge changes ending at the complete
mask. Intermediate masks need only the local property in Route.change. -/
namespace Frontier.Route
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {n m : I → ℕ} {q : ℕ}

theorem lift_path (hn : ∀ i, 0 < n i) (hq : 0 < q) (hs : ∀ i, m i ∣ q)
    (real : ∀ b, ∃ a, graph m b = graph n a) (b : I → ℕ) :
    Path n (graph m b) (graph n 0) := by
  induction q using Nat.strong_induction_on generalizing m b with
  | h q ih =>
    by_cases h : q = 1
    · have he : graph m b = graph n 0 := by
        funext i j
        have hi := Nat.dvd_one.mp (h ▸ hs i : m i ∣ 1)
        apply propext
        simp [graph,hi,Nat.ModEq,Nat.mod_one]
      rw [he]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨z,hz⟩ := decompose hq hp hd hs b
    have H (z y : I → ℕ) (hy : ∀ i, y i < p) :
        ∃ a, gated (graph (rest m p) z) (fun i => p ∣ m i) y = graph n a := by
      rw [← one_digit hq hp hd hs y z hy]
      exact real _
    have hr (z : I → ℕ) : ∃ a, graph (rest m p) z = graph n a := by
      obtain ⟨a,ha⟩ := H z (fun _ => 0) (fun _ => hp.pos)
      refine ⟨a,?_⟩
      rw [← ha]
      funext i j
      simp [gated]
    rw [hz]
    apply (gather hn hp.pos _ _ (H z) _ (fun i => Nat.mod_lt _ hp.pos)).trans
    exact ih (q/p) (Nat.div_lt_self hq hp.one_lt) (Nat.div_pos (Nat.le_of_dvd hq hd) hp.pos)
      (fun i => rest_dvd hd (hs i)) hr z

theorem to_complete (hn : ∀ i, 0 < n i) (a : I → ℕ) : Path n (graph n a) (graph n 0) :=
  lift_path hn (span_pos hn univ) (fun i => dvd_lcm (mem_univ i)) (fun b => ⟨b,rfl⟩) a

theorem along {F G : Mask I} (h : Path n F G) :
    score n univ G ≤ score n univ F := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact h.1.trans ih

theorem by_flips (hn : ∀ i, 0 < n i) (a : I → ℕ) :
    (Compact.area n univ 0).card ≤ (Compact.area n univ a).card := by
  have hh := along (to_complete hn a)
  rw [actual hn,actual hn] at hh
  rw [Compact.area_union,Compact.area_union]
  exact Int.ofNat_le.mp hh

end
end Frontier.Route
