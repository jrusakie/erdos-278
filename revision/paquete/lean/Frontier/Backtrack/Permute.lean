import Frontier.Backtrack.Paint
import Frontier.Rays.Tree

/-! All choices are made among explicit finite candidates. -/
namespace Frontier.Backtrack
open Finset Rays
open scoped Classical
noncomputable section
variable {p q d e : ℕ} {u v z f : Vector} {I : Type*} {n a b : I → ℕ} {s t : Finset I}

def pick {J : Type*} (S : Finset J) (a : J) := S.toList.headD a

theorem picked {J : Type*} {S : Finset J} (h : S.Nonempty) (a : J) : pick S a ∈ S := by
  obtain ⟨i,hi⟩ := h
  have he := mem_toList.mpr hi
  unfold pick
  apply mem_toList.mp
  cases hh : S.toList with
  | nil => rw [hh] at he; exact (List.not_mem_nil he).elim
  | cons => simp

def motions (d : ℕ) := (Relax.box (d*d) d).filter (Orbit.Motion d)

theorem padded (hd : 0 < d) (hf : Orbit.Motion d f) :
    ∃ g ∈ motions d, ∀ i < d, g i = f i := by
  let g := fun i => if i < d then f i else 0
  have hx (i) (hi : i < d) : g i = f i := ite_eq_left hi
  have hm : g ∈ Relax.box (d*d) d := by
    refine Relax.mem_box.mpr ⟨fun i hi => ite_eq_right hi,fun i hi => ?_⟩
    rw [hx _ hi,Nat.mul_div_cancel _ hd]
    exact (hf.lt hi).le
  refine ⟨g,mem_filter.mpr ⟨hm,⟨⟨?_,?_,?_⟩,?_⟩⟩,hx⟩
  · intro i hi
    rw [hx _ (mem_range.mp hi)]
    exact hf.perm.mapsTo hi
  · intro i hi j hj h
    rw [hx _ (mem_range.mp hi),hx _ (mem_range.mp hj)] at h
    exact hf.perm.injOn hi hj h
  · intro i hi
    obtain ⟨x,h,he⟩ := hf.perm.surjOn hi
    exact ⟨x,h,(hx _ (mem_range.mp h)).trans he⟩
  intro i hi j hj k hk
  rw [hx _ hi,hx _ hj]
  exact hf.keep i hi j hj k hk

def inverse (d : ℕ) (f : Vector) (x : ℕ) := pick ((range d).filter (fun j => f j = x%d)) 0

theorem back (hd : 0 < d) (hf : Orbit.Motion d f) (x : ℕ) :
    inverse d f x < d ∧ f (inverse d f x) = x%d := by
  obtain ⟨j,hj,h⟩ := hf.perm.surjOn (mem_range.mpr (Nat.mod_lt x hd))
  obtain ⟨h₁,h₂⟩ := mem_filter.mp (picked (S:=(range d).filter (fun i => f i = x%d))
    ⟨j,mem_filter.mpr ⟨hj,h⟩⟩ 0)
  exact ⟨mem_range.mp h₁,h₂⟩

end
end Frontier.Backtrack
