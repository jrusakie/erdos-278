import Frontier.Barrier.Pool

/-! A short interval contains an integer coprime to all the selected
primes. Its size adjusts the relative weight of the two fibres. -/
namespace Frontier.Barrier
open Finset
variable {m R h : ℕ} {s : Finset ℕ}

theorem Cluster.bounds (hc : Cluster m R s) :
    10 ≤ width m ∧ m < width m ∧ width m ≤ R ∧
    width m ^ 2 + 2 ≤ R ∧ 2 * ((m+1)*(m*width m)) ≤ R := by
  let B := width m
  have he : 10*(m+1)^2 ≤ B := (wide m).1
  have hp : 10 ≤ B := lower_width m
  have h₀ : m+1 ≤ (m+1)^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
  have h₁ : B ≤ B^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hr : 2*B^2 ≤ R := hc.lower
  refine ⟨hp,by change m < B; omega,by change B ≤ R; omega,by change B^2+2 ≤ R; omega,?_⟩
  apply le_trans _ hr
  rw [← Nat.mul_assoc (m+1),sq B]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_right
  exact (Nat.mul_le_mul_left (m+1) (Nat.le_succ m)).trans (by rw [← sq]; omega)

theorem fresh_factor (s : Finset ℕ) (N : ℕ) (hs : ∀ p ∈ s, p.Prime ∧ s.card < p) :
    ∃ j ≤ s.card, ∀ p ∈ s, p.Coprime (N+j) := by
  classical
  by_contra! h
  let t := range (s.card+1)
  have hx (j : ℕ) (hj : j ∈ t) : ∃ p ∈ s, p ∣ N+j := by
    obtain ⟨p,hp,hc⟩ := h j (mem_range_succ_iff.mp hj)
    exact ⟨p,hp,not_not.mp ((hs p hp).1.coprime_iff_not_dvd.not.mp hc)⟩
  choose! f hf hdiv using hx
  have ht : s.card < t.card := by simp [t]
  obtain ⟨i,hi,j,hj,hij,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    ht (f := f) (fun _ hx => hf _ hx)
  have hp := (hs (f i) (hf i hi)).2
  have h₁ := hdiv i hi
  have h₂ := hdiv j hj
  rw [← he] at h₂
  have hm : i ≡ j [MOD f i] := Nat.ModEq.add_left_cancel'
    N ((Nat.modEq_zero_iff_dvd.mpr h₁).trans (Nat.modEq_zero_iff_dvd.mpr h₂).symm)
  exact hij (hm.eq_of_lt_of_lt ((mem_range_succ_iff.mp hi).trans_lt hp)
    ((mem_range_succ_iff.mp hj).trans_lt hp))

structure Target (m R h q : ℕ) (s : Finset ℕ) : Prop where
  fresh : ∀ p ∈ s, p.Coprime q
  big : 1 < q
  small : q ≤ 2*R^2
  low : R^2 < h*q
  high : h*q ≤ R^2+(m+1)*h
  scale : R < m*q

theorem target (hc : Cluster m R s) (hh : 0 < h) (hle : h ≤ m*R) :
    ∃ q, Target m R h q s := by
  obtain ⟨hw,hm,hwr,_,_⟩ := hc.bounds
  have hp : 0 < R := by omega
  let N := R^2/h + 1
  obtain ⟨j,hj,hc'⟩ := fresh_factor s N (fun p h₀ =>
    ⟨(hc.short p h₀).1, hc.size.trans_lt ((hm.trans_le hwr).trans_le (hc.short _ h₀).2.1)⟩)
  rw [hc.size] at hj
  have hlow : R^2 < h*(N+j) :=
    (Nat.lt_mul_div_succ (R^2) hh).trans_le (Nat.mul_le_mul_left h (Nat.le_add_right _ _))
  have hu : h*(N+j) ≤ R^2+(m+1)*h := by
    rw [show h*(N+j)=h*(R^2/h)+(j+1)*h by unfold N; ring]
    exact Nat.add_le_add (Nat.mul_div_le _ _)
      (Nat.mul_le_mul_right h (Nat.add_le_add_right hj 1))
  have hs : R < m*(N+j) := by
    apply Nat.lt_of_mul_lt_mul_left (a := R)
    rw [← sq,← Nat.mul_assoc,Nat.mul_comm R m]
    exact hlow.trans_le (Nat.mul_le_mul_right _ hle)
  refine ⟨N+j,hc',?_,?_,hlow,hu,hs⟩
  · by_contra! hq
    have := Nat.mul_le_mul_left m hq
    omega
  · have h₀ : R ≤ R^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hp
    have h₁ := Nat.div_le_self (R^2) h
    unfold N
    omega

end Frontier.Barrier
