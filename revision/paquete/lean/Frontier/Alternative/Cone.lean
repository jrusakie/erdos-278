import Frontier.Alternative.Eliminate

/-! A finite theorem of alternatives with integral certificates on
both sides. This is the elimination proof of the linear alternative. -/
namespace Frontier.Alternative
open Finset
open scoped Classical
noncomputable section
variable {J : Type*} {j : J} {a : Finset J} {s : Finset (J → ℤ)}
variable {f g : J → ℤ} {w : J → ℕ} {C : (J → ℤ) → Prop}

theorem alternative (a : Finset J) (hc : Stable C) (h : ∀ f ∈ s, C f) :
    (∃ z, C z ∧ ∀ j ∈ a, z j ≤ 0) ∨ ∃ w, ∀ f ∈ s, 0 < test a w f := by
  induction a using Finset.induction_on generalizing s C with
  | empty =>
    by_cases hn : s.Nonempty
    · obtain ⟨f,hf⟩ := hn
      exact .inl ⟨f,h _ hf,by simp⟩
    exact .inr ⟨fun _ => 0,fun _ hf => (hn ⟨_,hf⟩).elim⟩
  | @insert j a hj ih =>
    rcases ih (next hc j) (keep hc h) with ⟨z,⟨hc',h₀⟩,hz⟩|⟨w,hw⟩
    · exact .inl ⟨z,hc',fun k hk =>
        (mem_insert.mp hk).elim (fun h => h.symm ▸ h₀) (hz k)⟩
    exact .inr (grow hj hw)

variable {I : Type*} [Fintype I]

def Cone (D : I → J → ℤ) (f : J → ℤ) :=
  ∃ r : I → ℕ, 0 < ∑ i, r i ∧ ∀ j, f j = ∑ i, (r i : ℤ)*D i j

theorem each (D : I → J → ℤ) (i : I) : Cone D (D i) := by
  refine ⟨fun k => if i = k then 1 else 0, by simp, ?_⟩
  intro j
  simp [ite_mul]

theorem closed (D : I → J → ℤ) : Stable (Cone D) := by
  rintro f g ⟨r,hr,hf⟩ ⟨t,ht,hg⟩ m n hm hn
  refine ⟨fun i => m.toNat*r i + n.toNat*t i, ?_, ?_⟩
  · rw [sum_add_distrib,← mul_sum,← mul_sum]
    exact Nat.add_pos_left (Nat.mul_pos (by omega) hr) _
  intro j
  dsimp only
  rw [hf,hg,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Int.toNat_of_nonneg hm.le,
    Int.toNat_of_nonneg hn.le]
  ring

variable [Fintype J]

theorem integral (D : I → J → ℤ)
    (h : ∀ w, ∃ i, test univ w (D i) ≤ 0) :
    ∃ r : I → ℕ, 0 < ∑ i, r i ∧ ∀ j, ∑ i, (r i : ℤ)*D i j ≤ 0 := by
  let s := univ.image D
  have hh : ∀ f ∈ s, Cone D f := fun f hf => by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hf
    exact each D i
  rcases alternative (univ : Finset J) (closed D) hh with ⟨f,⟨r,hr,he⟩,hf⟩|⟨w,hw⟩
  · exact ⟨r,hr,fun j => (he j) ▸ hf j (mem_univ _)⟩
  obtain ⟨i,hi⟩ := h w
  exact ((hw _ (mem_image_of_mem D (mem_univ i))).not_ge hi).elim

end
end Frontier.Alternative
