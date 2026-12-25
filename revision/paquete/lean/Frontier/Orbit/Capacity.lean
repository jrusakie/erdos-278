import Frontier.Orbit.Count
import Frontier.Orbit.Refine

/-! An intrinsic, unlabelled counting rule. At a prime p, first drop
the rows that stop reading, then split each block into at most p. -/
namespace Frontier.Orbit
open Finset
open scoped Classical
noncomputable section
variable {I : Type*} {n a b : I → ℕ} {s : Finset I} {d : ℕ}
variable {p k : ℕ} {F : Layers I}

def children (n : I → ℕ) (s : Finset I) (d p : ℕ) (F : Layers I)
    (k : ℕ) (P : I → Prop) :=
  (s.filter fun j => P j ∧ active n s d p (k+1) j).image (F (k+1))

structure Rules (n : I → ℕ) (s : Finset I) (d p : ℕ) (F : Layers I) : Prop where
  root : ∀ i j, F 0 i j ↔ i ∈ s ∧ j ∈ s
  blocks : ∀ k i j, F k i j ↔ active n s d p k i ∧ active n s d p k j ∧ F k i = F k j
  refine : ∀ k i j, F (k+1) i j → F k i j
  cap : ∀ k i, (children n s d p F k (F k i)).card ≤ p

theorem block (a : I → ℕ) (k i j) :
    branch n s d p a k i j ↔ active n s d p k i ∧ active n s d p k j ∧
      branch n s d p a k i = branch n s d p a k j := by
  constructor
  · rintro ⟨hi,hj,he⟩
    refine ⟨hi,hj,?_⟩
    funext x
    apply propext
    exact ⟨fun h => ⟨hj,h.2.1,he.symm.trans h.2.2⟩,fun h => ⟨hi,h.2.1,he.trans h.2.2⟩⟩
  rintro ⟨hi,hj,h⟩
  rw [h]
  exact ⟨hj,hj,Nat.ModEq.refl _⟩

theorem necessary (hp : 0 < p) (a : I → ℕ) : Rules n s d p (branch n s d p a) := by
  let Q := branch n s d p a
  refine ⟨(realized hp a).1,block a,?_,?_⟩
  · exact fun k _ _ hj => ⟨lower hj.1,lower hj.2.1,hj.2.2.of_dvd (pow_dvd_pow _ (Nat.le_succ k))⟩
  intro k i
  let t := children n s d p Q k (Q k i)
  have he (z : ↥t) : ∃ j, Q k i j ∧ active n s d p (k+1) j ∧ Q (k+1) j = z.val := by
    obtain ⟨j,hj,h⟩ := mem_image.mp z.property
    exact ⟨j,(mem_filter.mp hj).2.1,(mem_filter.mp hj).2.2,h⟩
  choose r hr using he
  let f (z : ↥t) : Fin p := ⟨a (r z) / p^k % p,Nat.mod_lt _ hp⟩
  have hin : Function.Injective f := by
    intro x y heq
    obtain ⟨hx,hx',hx''⟩ := hr x
    obtain ⟨hy,hy',hy''⟩ := hr y
    have hh : a (r x) ≡ a (r y) [MOD p^(k+1)] := by
      rw [pow_succ,digit]
      exact ⟨hx.2.2.symm.trans hy.2.2,congrArg Fin.val heq⟩
    have he := ((block (n := n) (s := s) (d := d) (p := p) a (k+1) (r x) (r y)).mp
      ⟨hx',hy',hh⟩).2.2
    exact Subtype.ext (hx''.symm.trans (he.trans hy''))
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective f hin

theorem encode (hp : 0 < p) (u : Finset (I → Prop)) :
    ∃ c : (I → Prop) → Fin p, u.card ≤ p → Set.InjOn c u := by
  by_cases hu : u.card ≤ p
  · have hh : Fintype.card ↥u ≤ p := by simpa only [Fintype.card_coe] using hu
    let f := Fintype.equivFin ↥u
    let c (x : I → Prop) : Fin p := if hx : x ∈ u then Fin.castLE hh (f ⟨x,hx⟩) else ⟨0,hp⟩
    refine ⟨c,fun _ x hx y hy he => ?_⟩
    unfold c at he
    rw [dite_eq_left (show x ∈ u from hx),dite_eq_left (show y ∈ u from hy)] at he
    have hz : f ⟨x,hx⟩ = f ⟨y,hy⟩ := Fin.ext (congrArg (fun z : Fin p => z.val) he)
    exact congrArg Subtype.val (f.injective hz)
  exact ⟨fun _ => ⟨0,hp⟩,fun he => (hu he).elim⟩

theorem permitted (hp : 0 < p) (h : Rules n s d p F) : Split n s d p F := by
  refine ⟨h.root,fun k => ?_⟩
  choose c hc using fun P => encode hp (children n s d p F k P)
  let f (i) := c (F k i) (F (k+1) i)
  refine ⟨f,fun i j => ?_⟩
  constructor
  · intro he
    have hu := (h.blocks _ _ _).mp he
    have hv := h.refine _ _ _ he
    refine ⟨hu.1,hu.2.1,hv,?_⟩
    unfold f
    rw [hu.2.2,((h.blocks _ _ _).mp hv).2.2]
  rintro ⟨hi,hj,he,hf⟩
  have hh := ((h.blocks _ _ _).mp he).2.2
  have hii : F k i i := (h.blocks _ _ _).mpr ⟨lower hi,lower hi,rfl⟩
  apply (h.blocks _ _ _).mpr
  refine ⟨hi,hj,?_⟩
  unfold f at hf
  rw [← hh] at hf
  exact hc _ (h.cap k i) (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi.1,hii,hi⟩,rfl⟩)
    (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj.1,he,hj⟩,rfl⟩) hf

theorem rule (h : Private n s d) (hp : p.Prime) :
    F ∈ palette n s d p ↔ Rules n s d p F := by
  constructor
  · intro he
    obtain ⟨x,_,rfl⟩ := mem_image.mp he
    exact necessary hp.pos _
  exact fun hr => (split_iff h hp).mpr (permitted hp.pos hr)

end
end Frontier.Orbit
