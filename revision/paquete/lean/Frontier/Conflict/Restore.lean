import Frontier.Conflict.Queries

/-! Read back a compatible suffix without optimizing the objective.
The replacement need not use the old high digits. -/
namespace Frontier.Conflict
open Finset Peel
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {n a b x y : I → ℕ}
variable {G H J C S T U : Edges I} {e : I × I} {i j : I} {d p : ℕ}

def scan (n : I → ℕ) (d : ℕ) (x a : I → ℕ) :=
  (Peel.menu (rest n d)).filter fun z =>
    decide (graph n (build n d x z) ⊆ graph n a)

def restore (n : I → ℕ) (d : ℕ) (x a : I → ℕ) :=
  let z := (scan n d x a).headD (fun _ => 0)
  fun i => build n d x z i % n i

theorem detected (hn : ∀ i, 0 < n i) (hd : 0 < d) (hk : key n d x ⊆ key n d y)
    (ha : Fits n d y a) : ∃ z, z ∈ scan n d x a := by
  obtain ⟨b,hb,hs⟩ := (criterion hn hd).mpr hk _ ha
  obtain ⟨v,hv⟩ := realize hn hd hb univ.offDiag
  have hm (i) : 0 < rest n d i := residual_pos (hn i) d
  obtain ⟨H,hH,hh⟩ := under hm (state n d x) v
  obtain ⟨z,hz,he⟩ := comes_from (mem_filter.mp hH).1
  refine ⟨z,List.mem_filter.mpr ⟨hz,decide_eq_true (sub.mpr (nested.mpr ?_))⟩⟩
  rw [split hn hd]
  exact (he.subset.trans hh).trans (hv.subset.trans (nested.mp hs))

theorem restored (hn : ∀ i, 0 < n i) (hd : 0 < d) (hk : key n d x ⊆ key n d y)
    (ha : Fits n d y a) :
    Fits n d x (restore n d x a) ∧ (∀ i, restore n d x a i < n i) ∧
    Compact.Nested n univ (restore n d x a) a := by
  let z := (scan n d x a).headD (fun _ => 0)
  have hz : z ∈ scan n d x a := by
    obtain ⟨u,hu⟩ := detected hn hd hk ha
    unfold z
    cases he : scan n d x a with
    | nil => rw [he] at hu; exact (List.not_mem_nil hu).elim
    | cons => simp
  have hs : graph n (build n d x z) ⊆ graph n a := of_decide_eq_true (List.mem_filter.mp hz).2
  have he (i) : restore n d x a i ≡ build n d x z i [MOD n i] := Nat.mod_modEq _ _
  refine ⟨fun i => ((he i).of_dvd (Nat.gcd_dvd_left _ d)).trans (full _ _ _ _ hn hd i),
    fun i => Nat.mod_lt _ (hn _),sub.mp ?_⟩
  rw [same he]
  exact hs

theorem simultaneous (hn : ∀ i, 0 < n i) (hd : 0 < d) (hk : key n d x ⊆ key n d y)
    (ha : Fits n d y a) (F : Finset (Finset I)) (w : Finset I → ℝ) (hw : ∀ s ∈ F, 0 ≤ w s) :
    Peel.joint n a F w ≤ Peel.joint n (restore n d x a) F w :=
  Peel.weighted hn (restored hn hd hk ha).2.2 F hw

end
end Frontier.Conflict
