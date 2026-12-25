import Frontier.Paths.Positive

/-! A failed test can be exposed by a set of positive demands
on the path alone. The pins outside the path are not disturbed. -/
namespace Frontier.Paths
open Finset Peel Conflict
open scoped Classical
noncomputable section

variable {I : Type*} {n a b c x y : I → ℕ} {S T U V W : Finset I}
variable {E F H K : Edges I} {i j k u v : I} {d e f : ℕ}
variable [Fintype I]

def Exposes (n : I → ℕ) (E : Edges I) (i j : I) (d : ℕ) (x : I → ℕ) :=
  ∃ F ⊆ E, F ⊆ graph n x ∧ ∀ y, F ⊆ graph n y → y i ≡ y j [MOD d]

theorem Arc.probe (ha : Arc E i j) (hh : x i ≡ x j [MOD Sieve.edge n i j]) :
    Exposes n E i j (Sieve.edge n i j) x := by
  rcases ha with he|he
  · exact ⟨{(i,j)},singleton_subset_iff.mpr he,
      singleton_subset_iff.mpr ((mem_graph _ _ _ _).mpr hh),fun _ h =>
        (mem_graph _ _ _ _).mp (singleton_subset_iff.mp h)⟩
  have ht := (Sieve.swap n x i j).mp ((mem_graph _ _ _ _).mpr hh)
  refine ⟨{(j,i)},singleton_subset_iff.mpr he,singleton_subset_iff.mpr ht,?_⟩
  intro y h
  exact (mem_graph _ _ _ _).mp <| (Sieve.swap n y i j).mpr (singleton_subset_iff.mp h)

theorem Segment.probe (hp : Segment n E i j T d) (ha : a i ≡ a j [MOD d]) :
    ∃ x, (∀ u ∉ T, x u = a u) ∧ Exposes n E i j d x := by
  induction hp generalizing a with
  | one hu _ => exact ⟨a,fun _ _ => rfl,hu.probe ha⟩
  | @cons i k j T e hu ht hi hj hv ih =>
    obtain ⟨z,hz,hz'⟩ := Nat.chineseRemainder' ha
    let b := Function.update a k z
    have hu₁ : b k = z := Function.update_self _ _ _
    have hu₂ : b j = a j := Function.update_of_ne ht.ends.1.symm _ _
    obtain ⟨x,hx,F,hF,hf,hf'⟩ := ih (a:=b) (by rwa [hu₁,hu₂])
    have hm : x i ≡ x k [MOD Sieve.edge n i k] := by
      rw [hx i hv,hx k ht.ends.2.1,hu₁,show b i = a i from Function.update_of_ne hi _ _]
      exact hz.symm
    obtain ⟨H,hH,hh,hh'⟩ := hu.probe hm
    refine ⟨x,?_,F ∪ H,union_subset hF hH,union_subset hf hh,?_⟩
    · intro u h
      rw [hx u (fun ht => h (mem_insert_of_mem ht))]
      exact Function.update_of_ne (fun he : u=k => h (mem_insert.mpr (Or.inl he))) _ _
    intro y hy
    exact ((hh' y (subset_union_right.trans hy)).of_dvd (Nat.gcd_dvd_left _ _)).trans
      ((hf' y (subset_union_left.trans hy)).of_dvd (Nat.gcd_dvd_right _ _))

def Test (n : I → ℕ) (E : Edges I) (S : Finset I) (a b : I → ℕ) :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ T ⊆ Sᶜ, ∀ d, Segment n E i j T d →
    (a i ≡ a j [MOD d] ↔ b i ≡ b j [MOD d])

def Positive (n : I → ℕ) (E : Edges I) (S : Finset I) (a b : I → ℕ) :=
  ∀ F ⊆ E, (∃ x, Fixed S a x ∧ F ⊆ graph n x) ↔ ∃ y, Fixed S b y ∧ F ⊆ graph n y

theorem Test.symm (h : Test n E S a b) : Test n E S b a :=
  fun i hi j hj T ht d hd => (h i hi j hj T ht d hd).symm

theorem Positive.symm (h : Positive n E S a b) : Positive n E S b a :=
  fun F hF => (h F hF).symm

theorem Positive.demand (h : Positive n E S a b) (hi : i ∈ S) (hj : j ∈ S)
    (ht : T ⊆ Sᶜ) (hp : Segment n E i j T d) (ha : a i ≡ a j [MOD d]) : b i ≡ b j [MOD d] := by
  obtain ⟨x,hx,F,hF,hf,hg⟩ := hp.probe ha
  have hh : Fixed S a x := fun u hu => hx u (fun h => mem_compl.mp (ht h) hu)
  obtain ⟨y,hy,he⟩ := (h F hF).mp ⟨x,hh,hf⟩
  rw [← hy i hi,← hy j hj]
  exact hg y he

theorem test_positive (hn : ∀ i, 0 < n i) :
    Test n E S a b ↔ Positive n E S a b := by
  constructor
  · intro h F hF
    rw [possible hn,possible hn]
    exact ⟨fun h₁ i hi j hj T ht d hd => (h _ hi _ hj _ ht _ (hd.weaken hF)).mp (h₁ _ hi _ hj _ ht _ hd),
      fun h₂ i hi j hj T ht d hd => (h _ hi _ hj _ ht _ (hd.weaken hF)).mpr (h₂ _ hi _ hj _ ht _ hd)⟩
  intro h i hi j hj T ht d hd
  exact ⟨h.demand hi hj ht hd,h.symm.demand hi hj ht hd⟩

end
end Frontier.Paths
