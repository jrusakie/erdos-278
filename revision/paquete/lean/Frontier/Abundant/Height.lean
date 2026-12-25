import Frontier.Abundant.Letters

/-! The low profile divided by the product of all private factors
has a denominator bounded by one factor per coordinate. -/
namespace Frontier.Abundant
open Finset Orbit Anchor
open scoped Classical
noncomputable section
variable {I : Type*} {n a b r x y : I → ℕ} {s A B : Finset I} {d q : ℕ} {i j : I}
variable {H : Finset I} {D : Finset ℕ} {M : ℕ}
def denom (n : I → ℕ) (A : Finset I) (d : ℕ) (a : I → ℕ) (x : ℕ) :=
  plain (rest n d) (slice n A d a x)
def numer (n : I → ℕ) (A : Finset I) (d : ℕ) (a : I → ℕ) (x : ℕ) :=
  Anchor.marked (rest n d) (slice n A d a x)

theorem ratio (hp : Private n A d) (a : I → ℕ) {x : ℕ} (hx : x < d) :
    profile n A d a x * denom n A d a x = plain (rest n d) A * numer n A d a x := by
  let L := slice n A d a x
  have hh : L ⊆ A := filter_subset _ _
  have hs : A \ L = A.filter (fun i => ¬ x ≡ a i [MOD (n i).gcd d]) := by
    ext i
    simp only [L,slice,mem_sdiff,mem_filter]
    tauto
  rw [factors hp a hx,prod_ite,← hs,plain,← prod_sdiff (f := rest n d) hh]
  change numer n A d a x * plain (rest n d) (A \ L) * denom n A d a x =
    plain (rest n d) (A \ L) * denom n A d a x * numer n A d a x
  ac_rfl

theorem denom_pos (hp : Private n A d) (a : I → ℕ) (x : ℕ) :
    0 < denom n A d a x :=
  prod_pos fun i _ => Cut.positive hp.pos d i

theorem distinct (h : Shape n s d D H) (ha : Full n (s \ H) d D a) (x : ℕ) :
    (slice n (s \ H) d a x).card ≤ D.card := by
  apply card_le_card_of_injOn (Anchor.low n d)
  · exact fun i hi => h.short _ (mem_filter.mp hi).1
  intro i hi j hj he
  obtain ⟨hu,hu'⟩ := mem_filter.mp (show i ∈ slice n (s \ H) d a x from hi)
  obtain ⟨hv,hv'⟩ := mem_filter.mp (show j ∈ slice n (s \ H) d a x from hj)
  change x ≡ a j [MOD Anchor.low n d j] at hv'
  rw [← he] at hv'
  exact ha.rigid _ (h.short _ hu) (mem_filter.mpr ⟨hu,rfl⟩)
    (mem_filter.mpr ⟨hv,he.symm⟩) (hu'.symm.trans hv')

theorem height (h : Shape n s d D H) (ha : Full n (s \ H) d D a)
    (hM : 0 < M) (hu : ∀ i ∈ s \ H, rest n d i ≤ M) (x : ℕ) :
    numer n (s \ H) d a x ≤ denom n (s \ H) d a x ∧
    denom n (s \ H) d a x ≤ M^D.card := by
  refine ⟨prod_le_prod (fun i _ => Nat.sub_le _ _),?_⟩
  have hh : denom n (s \ H) d a x ≤ ∏ _i ∈ slice n (s \ H) d a x, M :=
    prod_le_prod fun i hi => hu _ (mem_filter.mp hi).1
  rw [prod_const] at hh
  exact hh.trans (Nat.pow_le_pow_right hM (distinct h ha x))

end
end Frontier.Abundant
