import Frontier.Glue.Superpose

/-! A single square is the obstruction for independent menus containing
zero. This is different from testing one specified matrix of labels. -/
namespace Frontier.Glue
open Finset
open scoped Classical
noncomputable section

variable {V : Type*}
variable {r n : V → ℕ} {t : Finset V} {d : ℕ} {U : ℕ → Finset V} {C : ℕ → V → ℕ}

def Safe (n : V → ℕ) (t : Finset V) (d : ℕ) (M : V → (ℕ → ℕ) → Prop) :=
  ∀ C : ℕ → V → ℕ, (∀ i ∈ t, M i (fun x => C x i)) → ∀ b,
    Coordinated (rest n d) d (slice n t d b) C

theorem square {i j : V} (hi : i ∈ t) (hj : j ∈ t)
    (h : ∀ b, Coordinated (rest n d) d (slice n t d b) C)
    {x y : ℕ} (hx : x < d) (hy : y < d)
    (hu : x ≡ y [MOD (n i).gcd d]) (hv : x ≡ y [MOD (n j).gcd d])
    (he : C x j = C y j) :
    C x i ≡ C y i [MOD (rest n d i).gcd (rest n d j)] := by
  obtain ⟨a,z,hz⟩ := h (fun _ => y)
  have h₀ := hz x hx i (mem_filter.mpr ⟨hi,hu⟩)
  have h₁ := hz y hy i (mem_filter.mpr ⟨hi,Nat.ModEq.refl y⟩)
  have h₂ := hz x hx j (mem_filter.mpr ⟨hj,hv⟩)
  have h₃ := hz y hy j (mem_filter.mpr ⟨hj,Nat.ModEq.refl y⟩)
  rw [he] at h₂
  have hh := Nat.ModEq.add_left_cancel' _ (h₃.trans h₂.symm)
  exact Nat.ModEq.add_right_cancel' (z x) (((h₀.trans h₁.symm).of_dvd
    (Nat.gcd_dvd_left _ _)).trans ((hh.of_dvd (Nat.gcd_dvd_right _ _)).add_left _))

theorem safe_iff (hn : ∀ i, 0 < n i) (hd : 0 < d) {M : V → (ℕ → ℕ) → Prop}
    (h₀ : ∀ i ∈ t, M i (fun _ => 0)) :
    Safe n t d M ↔ ∀ i ∈ t, ∀ F, M i F → RowTest n t d i F := by
  refine ⟨?_,fun h C hC => superpose hn hd (fun i hi => h i hi _ (hC i hi))⟩
  intro h i hi F hF j hj hij x hx y hy hu hv
  let L : ℕ → V → ℕ := fun a k => if k = i then F a else 0
  have hm : ∀ k ∈ t, M k (fun x => L x k) := by
    intro k hk
    by_cases he : k = i
    · subst k
      simpa only [L,ite_eq_left rfl] using hF
    · simpa only [L,ite_eq_right he] using h₀ k hk
  simpa only [L,ite_eq_left rfl] using
    square hi hj (h L hm) hx hy hu hv (by simp only [L,ite_eq_right hij.symm])

theorem usable (hn : ∀ i, 0 < n i) (hd : d ∣ spanOf n t)
    (h : ∀ i ∈ t, RowTest n t d i (fun x => C x i)) (b : V → ℕ) :
    ∃ c, ∀ x < d, profile n t d (Cut.labels n t d b c) x =
      Cut.gap (rest n d) t (slice n t d b x) (C x) :=
  agree hn hd b ((board_iff (Cut.positive hn d) (fun _ _ => filter_subset _ _)).mp
    (superpose hn (Nat.pos_of_dvd_of_pos hd (span_pos hn _)) h b))

end
end Frontier.Glue
