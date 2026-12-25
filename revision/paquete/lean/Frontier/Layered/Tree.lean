import Frontier.Layered.Leaf

/-! Any plan with each row occurring once can be used inside a cell. -/
namespace Frontier.Layered
open Finset
variable {I : Type*} [DecidableEq I]
variable {n w a c : I → ℕ} {d : ℕ} {s t : Finset I}

def run (n w a : I → ℕ) : Plan I → ℕ → List (Entry I)
  | .empty, d => prune d [⟨fun z => if z = 0 then 1 else 0, a⟩]
  | .one i, d => prune d (leaves n w a i d)
  | .fork l r, d =>
    let p := spanOf n l.rows
    let q := spanOf n r.rows
    let m := middle p q d
    prune d (splice l.rows p q d (run n w a l (p.gcd m)) (run n w a r (q.gcd m)))

theorem sound (hn : ∀ i, 0 < n i) (T : Plan I) (hT : T.Valid)
    (hd : d ∣ spanOf n T.rows) {x : Entry I} (hx : x ∈ run n w a T d) :
    Admits w a x.lab ∧ x.vec = profile n T.rows d x.lab := by
  induction T generalizing d x with
  | empty =>
    rw [run] at hx
    obtain rfl := List.mem_singleton.mp (prune_subset _ _ hx)
    exact ⟨fun _ => Nat.ModEq.refl _,(profile_empty n _ hd).symm⟩
  | one i =>
    rw [run] at hx
    simp only [Plan.rows,span_one] at hd
    exact made hn hd (prune_subset _ _ hx)
  | fork L R hl hr =>
    rw [Plan.Valid] at hT
    rw [Plan.rows] at hd ⊢
    rw [run] at hx
    obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp (prune_subset _ _ hx)
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    obtain ⟨hu₁,hu₂⟩ := hl hT.1 (Nat.gcd_dvd_left _ _) hu
    obtain ⟨hv₁,hv₂⟩ := hr hT.2.1 (Nat.gcd_dvd_left _ _) hv
    constructor
    · intro i
      change stitch L.rows u.lab v.lab i ≡ _ [MOD w i]
      unfold stitch
      split
      · exact hu₁ i
      · exact hv₁ i
    · rw [glue_vec (Nat.pos_of_dvd_of_pos hd (span_pos hn _)),hu₂,hv₂]
      exact (stitch_profile hn hT.2.2 hd _ _).symm

theorem complete (hn : ∀ i, 0 < n i) (T : Plan I)
    (hd : d ∣ spanOf n T.rows) (hc : Admits w a c) :
    ∃ x ∈ run n w a T d, Below d x.vec (profile n T.rows d c) := by
  induction T generalizing d with
  | empty =>
    rw [run,Plan.rows,profile_empty n c hd]
    exact prune_covers d _ List.mem_cons_self
  | one i =>
    rw [run,Plan.rows]
    simp only [Plan.rows,span_one] at hd
    obtain ⟨x,hx,he⟩ := included hn hd hc
    rw [← he]
    exact prune_covers d _ hx
  | fork L R hl hr =>
    rw [Plan.rows] at hd ⊢
    let p := spanOf n L.rows
    let q := spanOf n R.rows
    let m := middle p q d
    obtain ⟨x,hx,hx'⟩ := hl (Nat.gcd_dvd_left p m)
    obtain ⟨y,hy,hy'⟩ := hr (Nat.gcd_dvd_left q m)
    have hmem : glue L.rows p q d x y ∈ splice L.rows p q d
        (run n w a L (p.gcd m)) (run n w a R (q.gcd m)) :=
      List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩
    obtain ⟨z,hz,hle⟩ := prune_covers d _ hmem
    rw [run,profile_merge hn _ _ hd]
    refine ⟨z,hz,hle.trans ?_⟩
    rw [glue_vec (Nat.pos_of_dvd_of_pos hd (span_pos hn _))]
    exact combine_mono (span_pos hn _) (span_pos hn _) hx' hy'

def best (n w a : I → ℕ) (T : Plan I) :=
  (run n w a T 1).headD ⟨fun _ => 0,a⟩

theorem optimal (hn : ∀ i, 0 < n i) (w a : I → ℕ) (T : Plan I) (hT : T.Valid) :
    let x := best n w a T
    Admits w a x.lab ∧ x.vec 0 = (clear n T.rows x.lab).card ∧
    ∀ c, Admits w a c → x.vec 0 ≤ (clear n T.rows c).card := by
  have he (y) (hy : y ∈ run n w a T 1) : best n w a T = y := by
    have hh : run n w a T 1 = [y] := by
      cases T <;> rw [run] at hy ⊢ <;> exact prune_scalar _ y hy
    rw [best,hh]; rfl
  obtain ⟨x,hx,_⟩ := complete hn T (one_dvd _) (w := w) (a := a) (c := a) (fun _ => Nat.ModEq.refl _)
  have h := sound hn T hT (one_dvd _) hx
  dsimp only
  refine ⟨by rw [he x hx]; exact h.1,by rw [he x hx,h.2,clear_size],?_⟩
  intro c hc
  obtain ⟨y,hy,hl⟩ := complete hn T (one_dvd _) hc
  rw [he y hy,clear_size]
  exact hl 0 Nat.zero_lt_one

end Frontier.Layered
