import Frontier.Glue.Pair

/-! Uniform independent menus containing constants. Realizing every
subfamily's hole count is equivalent here to gluing up to shifts. -/
namespace Frontier.Glue
open Finset
open scoped Classical
noncomputable section

variable {V : Type*}
variable {r n : V → ℕ} {t : Finset V} {d : ℕ} {U : ℕ → Finset V} {C : ℕ → V → ℕ}
variable {M : V → (ℕ → ℕ) → Prop}

def Counts (n : V → ℕ) (t : Finset V) (d : ℕ) (M : V → (ℕ → ℕ) → Prop) :=
  ∀ C : ℕ → V → ℕ, (∀ i ∈ t, M i (fun x => C x i)) → ∀ b,
    ∃ c, ∀ x < d, ∀ s ⊆ slice n t d b x,
      Cut.gap (rest n d) t s c = Cut.gap (rest n d) t s (C x)

theorem preserve (hn : ∀ i, 0 < n i) (h : Safe n t d M) : Counts n t d M := by
  intro C hc b
  obtain ⟨c,z,hz⟩ := h C hc b
  refine ⟨c,fun x hx s hs => ?_⟩
  have ht : s ⊆ t := hs.trans (filter_subset _ _)
  exact (shift (Cut.positive hn d) ht (x := z x) (fun i hi => hz x hx i (hs hi))).symm

theorem detect (hn : ∀ i, 0 < n i) (h₀ : ∀ i ∈ t, ∀ a, M i (fun _ => a))
    (h : Counts n t d M) : ∀ i ∈ t, ∀ F, M i F → RowTest n t d i F := by
  intro i hi F hF j hj hij x hx y hy hu hv
  let L : ℕ → V → ℕ := fun a k => if k = i then F a else F x
  have hm : ∀ k ∈ t, M k (fun x => L x k) := by
    intro k hk
    by_cases he : k = i
    · subst k
      simpa only [L,ite_eq_left rfl] using hF
    · simpa only [L,ite_eq_right he] using h₀ k hk (F x)
  obtain ⟨c,hc⟩ := h L hm (fun _ => y)
  have he : Cut.gap (rest n d) t {i,j} (L x) = Cut.gap (rest n d) t {i,j} (L y) := by
    have hs (z) (ha : z ≡ y [MOD (n i).gcd d]) (hb : z ≡ y [MOD (n j).gcd d]) :
        ({i,j} : Finset V) ⊆ slice n t d (fun _ => y) z :=
      insert_subset (mem_filter.mpr ⟨hi,ha⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hj,hb⟩))
    exact (hc x hx _ (hs x hu hv)).symm.trans (hc y hy _ (hs y (Nat.ModEq.refl _) (Nat.ModEq.refl _)))
  have hp := pair_visible (Cut.positive hn d) hi hj he
  simp only [L,ite_eq_left rfl,ite_eq_right hij.symm] at hp
  exact (hp.mp (Nat.ModEq.refl _)).symm

theorem counts_iff (hn : ∀ i, 0 < n i) (hd : 0 < d)
    (h₀ : ∀ i ∈ t, ∀ a, M i (fun _ => a)) :
    Counts n t d M ↔ Safe n t d M :=
  ⟨fun h => (safe_iff hn hd (fun i hi => h₀ i hi 0)).mpr (detect hn h₀ h),preserve hn⟩

theorem visible_lock [DecidableEq V] (hn : ∀ i, 0 < n i) (hd : 0 < d) {w : V → ℕ} :
    Counts n t d (Same w) ↔ ∀ i ∈ t, lock n t d i ∣ w i :=
  (counts_iff hn hd (fun _ _ a => ⟨a,fun _ => Nat.ModEq.refl _⟩)).trans (least_lock hn hd)

end
end Frontier.Glue
