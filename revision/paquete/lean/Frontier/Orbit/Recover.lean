import Frontier.Orbit.Factors
import Frontier.Orbit.Extension
import Frontier.Barrier.Unique

/-! Each count identifies *which* rows were active. The entire profile
determines all lower labels. -/
namespace Frontier.Orbit
open Finset Relabel Menu
open scoped Classical
noncomputable section
variable {I : Type*} {n a b : I → ℕ} {s : Finset I} {d : ℕ}

def lowSize (n : I → ℕ) (d : ℕ) (i : I) := (n i).gcd d

theorem Private.inj (h : Private n s d) : Set.InjOn (rest n d) s := by
  intro i hi j hj he
  by_contra hn
  have hc := h.sep _ hi _ hj hn
  rw [← he] at hc
  exact (h.large i hi).ne' ((Nat.coprime_self _).mp hc)

theorem Private.independent (h : Private n s d) : Barrier.Independent (s.image (rest n d)) := by
  constructor
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact h.large i hi
  intro p hp q hq he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
  exact h.sep i hi j hj (fun h => he (congrArg _ h))

theorem marked (h : Private n s d) (a : I → ℕ) {x : ℕ} (hx : x < d) :
    profile n s d a x = Barrier.part (s.image (rest n d)) ((slice n s d a x).image (rest n d)) := by
  rw [factors h a hx,Barrier.part,prod_image h.inj]
  apply prod_congr rfl
  intro i hi
  apply if_congr _ rfl rfl
  constructor
  · exact fun he => mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩,rfl⟩
  intro he
  obtain ⟨j,hj,hij⟩ := mem_image.mp he
  obtain ⟨hj',hh⟩ := mem_filter.mp hj
  rwa [← h.inj hj' hi hij]

theorem hear (h : Private n s d) {x y : ℕ} (hx : x < d) (hy : y < d) :
    profile n s d a x = profile n s d b y ↔
      ∀ i ∈ s, (x ≡ a i [MOD (n i).gcd d] ↔ y ≡ b i [MOD (n i).gcd d]) := by
  have ha : slice n s d a x ⊆ s := filter_subset _ _
  have hb : slice n s d b y ⊆ s := filter_subset _ _
  constructor
  · rw [marked h a hx,marked h b hy]
    intro he
    have hh := Barrier.identify h.independent (image_mono _ ha) (image_mono _ hb) he
    have hs := (image_eq_image_iff_of_injOn h.inj ha hb).mp hh
    intro i hi
    have hu := Finset.ext_iff.mp hs i
    simpa [slice,hi] using hu
  intro he
  rw [factors h a hx,factors h b hy]
  exact prod_congr rfl fun i hi => if_congr (he i hi) rfl rfl

theorem marked_label (h : Private n s d) (he : Equivalent d (profile n s d a) (profile n s d b)) :
    ∃ f, Motion d f ∧ ∀ i ∈ s, f (a i % d) ≡ b i [MOD (n i).gcd d] := by
  obtain ⟨f,⟨hf,hh⟩,hx,hy⟩ := he
  rw [full (regular h a),full (regular h b)] at hf
  rw [full (regular h a)] at hh hx hy
  refine ⟨f,⟨hf,fun x h₁ y h₂ e hd => ⟨hh _ (mem_range.mpr h₁) _ (mem_range.mpr h₂) e hd,
    hy _ (mem_range.mpr h₁) _ (mem_range.mpr h₂) e hd⟩⟩,?_⟩
  intro i hi
  have hl := Nat.mod_lt (a i) h.dpos
  have hr := mem_range.mp (hf.mapsTo (mem_range.mpr hl))
  exact ((hear h hl hr).mp (hx _ (mem_range.mpr hl)).symm i hi).mp
    ((Nat.mod_modEq _ d).of_dvd (Nat.gcd_dvd_right _ _))

theorem match_iff (h : Private n s d) :
    Equivalent d (profile n s d a) (profile n s d b) ↔ Same (lowSize n d) s a b := by
  constructor
  · intro he
    obtain ⟨f,hf,hm⟩ := marked_label h he
    intro i hi j hj e h₁ h₂
    have hd := h₁.trans (Nat.gcd_dvd_right _ _)
    have h₃ := (Nat.mod_modEq (a i) d).of_dvd hd
    have h₄ := (Nat.mod_modEq (a j) d).of_dvd hd
    have h₅ := (hm i hi).of_dvd h₁
    have h₆ := (hm j hj).of_dvd h₂
    have hk := hf.keep _ (Nat.mod_lt (a i) h.dpos) _ (Nat.mod_lt (a j) h.dpos) e hd
    exact ⟨fun ht => h₅.symm.trans ((hk.mp (h₃.trans (ht.trans h₄.symm))).trans h₆),
      fun ht => h₃.symm.trans ((hk.mpr (h₅.trans (ht.trans h₆.symm))).trans h₄)⟩
  intro he
  obtain ⟨f,hf,hm⟩ := extend h.dpos (fun i _ => Nat.gcd_dvd_right _ _) he
  unfold Equivalent Carries
  rw [full (regular h a),full (regular h b)]
  refine ⟨f,⟨hf.perm,fun x hx y hy e hd => (hf.keep _ (mem_range.mp hx) _ (mem_range.mp hy) e hd).mp⟩,
    ?_,fun x hx y hy e hd => (hf.keep _ (mem_range.mp hx) _ (mem_range.mp hy) e hd).mpr⟩
  intro x hx
  exact ((hear h (mem_range.mp hx) (mem_range.mp (hf.perm.mapsTo hx))).mpr
    (fun i hi => hm i hi x (mem_range.mp hx))).symm

end
end Frontier.Orbit
