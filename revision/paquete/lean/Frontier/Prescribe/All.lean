import Frontier.Prescribe.Matrix

/-! One prefix. Every graph is unavoidable for some genuine set
continuation, including the complete graph. -/
namespace Frontier.Prescribe
open Finset Orbit Menu
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [LinearOrder I]
variable {q : I × I → ℕ} {n p : I → ℕ} {i j : I} {x y : Vector}

theorem size (ht : Tags n p) (hp : ∀ i j, i < j → ((n i).gcd (n j)).Prime)
    (hr : ∀ G : I → I → Prop, ∃ a : I → ℤ, Shows n G a)
    {S : Finset Vector}
    (hs : Basis (spanOf n univ) (universeOf Family.size (rows n p) (spanOf n univ)) S) :
    S.card = 2^(Fintype.card I).choose 2 := by
  have ha (v : ↥S) : ∃ a : Vector, mark n p a = v.val := hs.1 v.property
  choose a he using ha
  let f (z : ↥S) : ↥(arcs I).powerset :=
    ⟨graph n p (a z),mem_powerset.mpr (filter_subset _ _)⟩
  have hd := ht.separate.dpos
  have hin : Function.Injective f := by
    intro v w h
    have hh := classify (x := a v) (y := a w) ht hp (congrArg Subtype.val h)
    rw [he,he] at hh
    exact Subtype.ext (unique hd hs.2.2 v.property w.property hh
      ((Relabel.rigidity hd).mp ⟨PriceLe.refl rfl,PriceLe.refl rfl⟩))
  have hon : Function.Surjective f := by
    intro z
    obtain ⟨b,hb⟩ := hr (fun i j => (i,j) ∈ z.val)
    obtain ⟨x,hx⟩ := all_graphs ht z.val (mem_powerset.mp z.property) b hb
    obtain ⟨y,hy,hh⟩ := (inevitable ht.separate x hs.1).mp (hs.2.1 _ ⟨x,rfl⟩)
    let w : ↥S := ⟨_,hy⟩
    have hv : Equivalent (spanOf n univ) (mark n p x) (mark n p y) :=
      (match_iff ht.separate).mpr hh
    have hw : mark n p (a w) = mark n p y := he w
    rw [← hw] at hv
    exact ⟨w,Subtype.ext ((detect ht hv).symm.trans hx)⟩
  have hc := Fintype.card_congr (Equiv.ofBijective f ⟨hin,hon⟩)
  rw [Fintype.card_coe,Fintype.card_coe,card_powerset,arcs,card_product_filter_lt,card_univ] at hc
  exact hc

theorem graphs (I : Type) [Fintype I] [LinearOrder I] :
    ∃ n p : I → ℕ, Tags n p ∧ Function.Injective (added n p) ∧
      number Family.size (rows n p) (spanOf n univ) = 2^(Fintype.card I).choose 2 ∧
      ∀ G : I → I → Prop, ∀ k, ∃ t, Extension n p k t ∧
        ∀ b : ↥(rows n p ∪ t) → ℤ, den _ b → Shows (added n p) G (b ∘ embed n p t) := by
  obtain ⟨q,hq,_,hi⟩ := choose_primes (I × I) 1
  let n := base q
  obtain ⟨p,hp⟩ := available (positive hq)
  have he (i j : I) (h : i < j) : ((n i).gcd (n j)).Prime := by
    rw [show (n i).gcd (n j) = q (i,j) from pair hq hi h]
    exact hq _
  refine ⟨n,p,hp,hp.injective,?_,?_⟩
  · obtain ⟨S,hS,heq,_⟩ := Orbit.exact hp.separate
    exact heq.symm.trans (size hp he (realize hq hi) hS)
  intro G k
  obtain ⟨a,ha⟩ := realize hq hi G
  obtain ⟨t,ht,hh⟩ := hp.force a k
  refine ⟨t,ht,?_⟩
  intro b hb i j hij
  rw [hp.gcd hij.ne]
  exact (ha _ _ hij).trans (hh _ hb i j _ (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))

end
end Frontier.Prescribe
