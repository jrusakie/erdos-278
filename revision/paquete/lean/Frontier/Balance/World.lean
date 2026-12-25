import Frontier.Balance.Force
import Frontier.Prescribe.Density

/-! From factors to genuine sets of distinct moduli. -/
namespace Frontier.Balance
open Finset
open scoped Classical
noncomputable section
open Barrier Orbit Menu
variable {s t : Finset ℕ} {k d : ℕ}

def rows (d : ℕ) (s : Finset ℕ) := s.image (fun p => d*p)

theorem low (hd : 0 < d) {p : ℕ} (hp : 1 < p) :
    Family.size (d*p) = d*p ∧ (Family.size (d*p)).gcd d = d ∧ rest Family.size d (d*p) = p := by
  have he : Family.size (d*p) = d*p := max_eq_right (Nat.mul_pos hd (by omega))
  rw [rest,he,Nat.gcd_eq_right (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hd]
  exact ⟨rfl,rfl,rfl⟩

theorem private_rows (hd : 0 < d) (hi : Independent s) (hn : s.Nonempty) :
    Private Family.size (rows d s) d := by
  refine ⟨Family.positive,?_,?_,?_⟩
  · obtain ⟨p,hp⟩ := hn
    have hh : Family.size (d*p) ∣ spanOf Family.size (rows d s) :=
      dvd_lcm (mem_image_of_mem (fun p => d*p) hp)
    rw [(low hd (hi.large _ hp)).1] at hh
    exact (dvd_mul_right _ _).trans hh
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    rw [(low hd (hi.large _ hp)).2.2]
    exact hi.large _ hp
  intro x hx y hy he
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  rw [(low hd (hi.large _ hp)).2.2,(low hd (hi.large _ hq)).2.2]
  exact hi.sep _ hp _ hq (by rintro rfl; contradiction)

theorem period (hd : 0 < d) (hi : Independent s) (hn : s.Nonempty) :
    spanOf Family.size (rows d s) = d * ∏ p ∈ s, p := by
  have hh := private_rows hd hi hn
  have he : spanOf (rest Family.size d) (rows d s) = ∏ p ∈ s, p := by
    refine (lcm_eq_prod (f := rest Family.size d) (s := rows d s)
      (fun i hi j hj => hh.sep i hi j hj)).trans ?_
    rw [rows,prod_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hd he)]
    exact prod_congr rfl fun p hp => (low hd (hi.large _ hp)).2.2
  rw [← he,Cut.span_rest hh.pos hh.divides,Nat.mul_div_cancel' hh.divides]

theorem Allowed.far {P : ℕ} (h : Allowed k P s) (hd : 0 < d) :
    ∀ x ∈ rows d s, k < x := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  exact (h.fresh p hp).1.trans_le (Nat.le_mul_of_pos_left _ hd)

theorem Allowed.shared (h : Allowed k (spanOf Family.size t) s) (hd : d ∣ spanOf Family.size t)
    (hn : s.Nonempty) :
    (spanOf Family.size t).gcd (spanOf Family.size (rows d s)) = d := by
  have he : (∏ p ∈ s, p).Coprime (spanOf Family.size t) :=
    Nat.coprime_prod_left_iff.mpr fun p hp => (h.fresh p hp).2
  rw [period (Nat.pos_of_dvd_of_pos hd (span_pos Family.positive _)) h.indep hn,
    Nat.gcd_comm,he.gcd_mul_right_cancel,Nat.gcd_eq_left hd]

def vec (t : Finset ℕ) (d : ℕ) (a : Vector) : Fin d → ℕ :=
  fun i => profile Family.size t d a i.val

def choices (t : Finset ℕ) (d : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset (fun _ => range (spanOf Family.size t+1))).filter
    (fun v => ∃ a, vec t d a = v)

theorem available (hd : 0 < d) (t : Finset ℕ) (a : Vector) : vec t d a ∈ choices t d := by
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,a,rfl⟩
  intro i
  rw [mem_range,Nat.lt_succ_iff]
  exact (single_le_sum (f := profile Family.size t d a)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr i.isLt)).trans (profile_mass _ _ hd _)

theorem volume_eq (t : Finset ℕ) (d : ℕ) (a : Vector) :
    (∏ i, vec t d a i) = volume d (profile Family.size t d a) :=
  Fin.prod_univ_eq_prod_range _ _

end
end Frontier.Balance
